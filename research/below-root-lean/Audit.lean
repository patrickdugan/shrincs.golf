import CodeWLowerJointGhost
import CodeWLowerAdaptive

namespace ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring

-- CodeWLowerSplit
#print axioms Consumes
#print axioms first_step
#print axioms uses_field
#print axioms field_read
#print axioms witness_read
#print axioms Free
#print axioms free_forward
#print axioms free_update
#print axioms free_of_improper
#print axioms offer
#print axioms winning
#print axioms winning_eq
#print axioms Win
#print axioms win_rejoin
#print axioms reserved
#print axioms plain_count
#print axioms reserved_plain
#print axioms reserved_count
#print axioms missing_consumed
#print axioms remaining
#print axioms free_debit
#print axioms upper_of_no_win
#print axioms outstanding
#print axioms binding_debit
#print axioms reductionFee
#print axioms inputFee
#print axioms split_fee
#print axioms savedFee
#print axioms split_schedule
#print axioms saving
#print axioms saving_price
#print axioms allowance
#print axioms split_paid
#print axioms after_split
#print axioms below_of_split
#print axioms halfOut
#print axioms half_price
#print axioms edge_answer
#print axioms fieldFee
#print axioms priced_source
#print axioms saved_wire
#print axioms funded
#print axioms missing_fresh

-- SmallRank
#print axioms unpackCoefficients
#print axioms coefficient_at
#print axioms packedRow
#print axioms row
#print axioms diff
#print axioms rowsOK
#print axioms rows₀
#print axioms rows₁
#print axioms rows₂
#print axioms rows
#print axioms unpack_len
#print axioms packed_len
#print axioms row_len
#print axioms pref
#print axioms pref_zero
#print axioms row_at
#print axioms row_lookup
#print axioms packed_at
#print axioms pref_step
#print axioms pref_mono
#print axioms fits
#print axioms window
#print axioms origin_rank
#print axioms row_of_zero
#print axioms need
#print axioms Bracket
#print axioms initial_bracket
#print axioms select_in_bracket
#print axioms digit_spec
#print axioms done_spec

-- WordMass
#print axioms one_bracket
#print axioms unrank_injective
#print axioms word_injective
#print axioms one_word

-- LayerPrice
#print axioms leaf_carry
#print axioms layer_sources
#print axioms one_layer_word

-- CodeWLowerAdaptive
#print axioms fresh
#print axioms exact_low_half
#print axioms second
#print axioms twoDraws
#print axioms joint_independent
#print axioms next_price
#print axioms conditional_gap
#print axioms fr_product
#print axioms exclusions
#print axioms charge_on_reached
#print axioms survive
#print axioms terminal_adjusted
#print axioms chain_adjusted
#print axioms Inspection
#print axioms Inspection.FreshUntil
#print axioms Inspection.play
#print axioms Inspection.weighed
#print axioms Inspection.step
#print axioms Inspection.adaptive
#print axioms Inspection.terminal
#print axioms Inspection.chain
#print axioms frac_strict
#print axioms lowInterval
#print axioms mem_low
#print axioms mass_low
#print axioms mass_remaining
#print axioms no_uniform_step


-- CodeWLowerGhost
#print axioms Inspection.ghost
#print axioms Inspection.ghost_first
#print axioms Inspection.ghost_cap
#print axioms Inspection.terminal_mass
#print axioms Inspection.chain_mass
#print axioms Inspection.terminal_ghost
#print axioms Inspection.chain_ghost
#print axioms Inspection.terminal_cap
#print axioms Inspection.chain_cap
#print axioms Inspection.twoCandidates
#print axioms Inspection.ghost_strict

-- CodeWLowerJointGhost
#print axioms Joint.Test
#print axioms Joint.fires
#print axioms Joint.only_output
#print axioms Joint.joint_mass
#print axioms Joint.Eligible
#print axioms Joint.room
#print axioms Joint.visited
#print axioms Joint.visit_eq
#print axioms Joint.worlds
#print axioms Joint.charged
#print axioms Joint.joint_refresh
#print axioms Joint.charged_price
#print axioms Joint.anyHit
#print axioms Joint.remaining
#print axioms Joint.shared_price
#print axioms Joint.shared_cap
#print axioms Joint.transfer
#print axioms Joint.planted
#print axioms Joint.first_hit
#print axioms Joint.planted_bound

end ShrincsGolfCandidate.Match.Tapered.Closure.Frontier.Replay.Ring
