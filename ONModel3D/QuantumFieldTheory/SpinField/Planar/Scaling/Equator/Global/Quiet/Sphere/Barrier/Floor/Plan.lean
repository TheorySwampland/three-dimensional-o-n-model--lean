module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Floor.Stock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Pressure

/-! Any fixed number of annulus pairs is available on the same mesh,
with one field ceiling and a single choice of starting scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Floor

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {δ ε : ℝ} {u : ℕ → ℕ}

private theorem multiple_level (hu : ∀ j, 0 < u j) (ht : Tendsto u atTop atTop) {m : ℕ}
    (hm : 0 < m) : Tendsto (fun j => m*u j) atTop (level u) := by
  refine tendsto_level (tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (u j) hm) ht)
    (Nat.cast_pos.mpr hm) (tendsto_const_nhds.congr fun j => ?_)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hu j)).ne']

theorem plan (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (c : Spacing) (hu : ∀ j, 0 < u j) (ht : Tendsto u atTop atTop)
    (hδ : 0 < δ) (hε : 0 < ε) (hr : Reflected ν u) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∃ q : ℕ, 2 ≤ q ∧ ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ᶠ j in atTop,
      8 ≤ q*u j ∧ ∀ᶠ Ω : Finset Site in atTop,
        Shell.Stock ν K (1+ε) (δ*((mesh (u j)).val^3*(z (mesh (u j))).val)) Ω (q*u j) n := by
  intro z
  obtain ⟨K,hK,hp'⟩ := hr.pressure hν ε hε
  obtain ⟨q,hq,hb⟩ := budget hν hS hp c hu ht hK hδ
  let d (j : ℕ) := δ*((mesh (u j)).val^3*(z (mesh (u j))).val)
  have hs (m : ℕ) (hm : q ≤ m) : ∀ᶠ j in atTop, ∀ᶠ Ω : Finset Site in atTop,
      Shell.Supply ν K (1+ε) (d j) Ω (m*u j) := by
    have hg := multiple_level hu ht (by omega : 0 < m)
    filter_upwards [hg.eventually hp', hb] with j hj hk
    obtain ⟨w,hw,ha⟩ := hj
    filter_upwards [eventually_ge_atTop (Pressure.volume (m*u j))] with Ω hΩ
    exact ⟨hΩ,w,⟨hw,ha⟩,fun x => (hw.2.2 x).trans (hk _ (Nat.mul_le_mul_right (u j) hm))⟩
  have hstock (n : ℕ) : ∀ m ≥ q, ∀ᶠ j in atTop, ∀ᶠ Ω : Finset Site in atTop,
      Shell.Stock ν K (1+ε) (d j) Ω (m*u j) n := by
    induction n with
    | zero =>
      intro m hm
      exact .of_forall fun _ => .of_forall fun _ => trivial
    | succ n ih =>
      intro m hm
      have h64 : m ≤ 64*m := Nat.le_mul_of_pos_left _ (by decide)
      have h1024 : m ≤ 1024*m := Nat.le_mul_of_pos_left _ (by decide)
      filter_upwards [hs m hm, hs (64*m) (hm.trans h64), ih (1024*m) (hm.trans h1024)]
        with j hj hj' hj''
      filter_upwards [hj, hj', hj''] with Ω h₀ h₁ h₂
      simpa only [Shell.Stock, Nat.mul_assoc] using And.intro h₀ (And.intro h₁ h₂)
  refine ⟨q,hq,K,hK,fun n => ?_⟩
  filter_upwards [ht.eventually_ge_atTop 8, hstock n q le_rfl] with j hj hplan
  exact ⟨hj.trans (Nat.le_mul_of_pos_left _ (by omega)),hplan⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Floor
end
