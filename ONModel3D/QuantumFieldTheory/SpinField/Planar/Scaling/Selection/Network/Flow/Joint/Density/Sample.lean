module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Recurrence

/-! Sum the exact and inserted contact equations for each measured sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open scoped Matrix Classical

namespace Annulus

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {N : Tuning κ} {Z₀ Z : Family → J} {I : Family → Point 2 → J}
    {q e m : J} {D P : Matrix κ κ J}

structure Sample (F : Frame κ) (N : Tuning κ) (Z₀ Z : Family → J)
    (I : Family → Point 2 → J) (q e m : J) (D : Matrix κ κ J)
    (A : Rooted → κ → J) (H U R : Rooted → J) (W : Fin 2 → κ → J)
    (t : Rooted) : Prop where
  edge : ∀ i, Sums (fun n => stem F N Z q t n i) (A t i)
  husk : Sums (fun n => q^n * Z (F.husk N (t,n))) (U t)
  base : ∀ n, e * Z₀ (plain t) = q^n * Z (F.husk N (t,n)) +
    ∑ j ∈ Finset.range n, ∑ i, stem F N Z q t j i * (D *ᵥ W t.2.2) i
  source : Sums (masked F N Z I q m t) (H t - U t * m)
  trueSum : Sums (near F N Z₀ I e m t) (R t)
  cut : Contact F N Z₀ Z I q e m D t

variable [FiniteDimensional ℝ J] {A : Rooted → κ → J} {H U R : Rooted → J}
    {W : Fin 2 → κ → J} {t : Rooted} {c : Fin 2}

theorem Sample.point (s : Sample F N Z₀ Z I q e m D A H U R W t) :
    e * Z₀ (plain t) = A t ⬝ᵥ (D *ᵥ W t.2.2) :=
  s.husk.constant s.base (Sums.dot (a := stem F N Z q t) s.edge _)

variable (g : ∀ k, Sample F N Z₀ Z I q e m D A H U R W (F.sample N k c))

include g in
omit [FiniteDimensional ℝ J] in
theorem sample_input (i : κ) :
    Sums (fun n => input F N Z₀ I e m c n i) (inputRow F N c R i) :=
  Sums.weighted (fun k => (g k).trueSum) (F.ends.left i)

include g in
theorem Sample.read (s : Sample F N Z₀ Z I q e m D A H U R W t) (hc : t.2.2 = c) :
    R t = H t - U t * m + A t ⬝ᵥ (D *ᵥ inputRow F N c R) := by
  subst c
  exact Sums.feedback (p := stem F N Z q t) (q := fun n => D *ᵥ input F N Z₀ I e m t.2.2 n)
    s.trueSum s.source s.edge (Sums.mat D (p := input F N Z₀ I e m t.2.2) (sample_input g)) s.cut

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
