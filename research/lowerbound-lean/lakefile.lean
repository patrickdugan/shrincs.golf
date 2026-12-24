import Lake
open Lake DSL

package LowerBoundStudy where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target] lean_lib LowerBound
