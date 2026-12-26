module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Choice

/-! A minimum positive first zero is simple for a reference law
with vanishing one-sided squares. The marked windows witnessing
simplicity remain inside the support of the first component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil Filter QFTInfra.Foundation
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ} {D : Set (Point 2)} {A : Source}
  {x : Point 2} {f : ℕ → RealTest}

theorem track_point (U : Ultrafilter ℕ) (hm : RegularLaw μ) (hu : UnitCovariance μ Δ)
    (hd : 0 < Δ) (hd' : Δ < 3/2) (ha : Valid A) (hf : Concentrates f x) :
    ∃ c, Tracks (U : Filter ℕ) μ A f c := by
  obtain ⟨C, _, hc⟩ := price_bound hu hd hd' (ha 1)
  refine tracks U hm ha (Eventually.of_forall hf.window) (C := C) ?_
  exact Eventually.of_forall fun n => by
    simpa only [(hf.1 n).2.2,mul_one] using hc _ (hf.window n)

theorem simple_minimum (hm : RegularLaw μ) (hu : UnitCovariance μ Δ)
    (hd : 0 < Δ) (hd' : Δ < 3/2) (hs : SquareZero μ) (ha : SupportedIn D A)
    (hp : 0 < first μ A) (hl : Minimum μ D A) :
    multiplicity μ A = 1 ∧ ∃ x ∈ D, Visible μ A x := by
  let m := multiplicity μ A - 1
  let w := position μ A
  let F := slope μ A m w
  have he : F (A 0) ≠ 0 := slope_base hm ha.valid hp
  obtain ⟨x,hx,f,b,hf,hb,hf',hsupp⟩ := choose_small
    (fun _ _ hu hv => slope_add hm ha.valid hu hv m w)
    (fun _ hc _ hu => slope_smul hm ha.valid hu hc m w) (ha.valid 0) he
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨c,ht⟩ := track_point U hm hu hd hd' ha.valid hf
  have hn := ht.nonzero hm ha.valid hf.window (m := m) (z := w) hb
    (Eventually.of_forall hf')
  have hc := ht.thin hm ha.valid hf.window
    ((hs x f hf _ (ha.valid 1)).mono_left (Ultrafilter.of_le _))
  have hi (i : ℕ) : Inside D (f i) := ⟨hf.window _, (hsupp i).trans (ha 0).2.2⟩
  have hm' := ht.simple hm ha.valid hf.window hc hp (fun i => hl _ (hi i)) hn
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (position_ne hp)
  refine ⟨hm', x, (ha 0).2.2 hx, f, b / ‖w‖, hf, div_pos hb hw, fun n => ?_⟩
  rw [div_le_iff₀' hw, ← norm_mul]
  simpa only [F, m, hm', Nat.sub_self, Pencil.slope, iteratedDeriv_zero] using hf' n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
