module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
import Mathlib.Tactic.FieldSimp

/-! One physical ball is sufficient. Reading a fixed template on
the dilated mesh with the corresponding field multiplier produces
the rescaled observation exactly, on the original spin space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {Δ k : ℝ}

def observe (hS : IsRawField S) (a z : Spacing) (F : Test) : Observable :=
  ⟨_,F.continuous.comp ((lattice_scaled hS (fun _ => z)).continuous a)⟩

/-- The ball has physical radius one quarter, regardless of mesh.
No tests other than the inner template and the heat bond occur
in the three entries. -/
def Wall (A : Annulus) (ν : State) (hS : IsRawField S) (Q : FieldLaw 2) : Prop :=
  ∀ a z : ℕ → Spacing, Vanishing a →
    Tendsto (fun i => law ν S (fun _ => z i) (a i)) atTop (𝓝 Q) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      Gram ν (a i).val⁻¹ 1 (observe hS (a i) (z i) (A.inner 1 m)) (Real.sqrt (1+δ)) δ

def multiplier (Δ : ℝ) (r z : Spacing) : Spacing :=
  ⟨r.val ^ Δ * z.val,mul_pos (Real.rpow_pos_of_pos r.property _) z.property⟩

theorem lattice_field (hS : IsRawField S) (Δ : ℝ) (r a z : Spacing)
    (σ : SpinConfiguration 2) :
    field Δ r (z.val • S a σ) =
      (multiplier Δ r z).val • S (Dilation.mesh (reciprocalScale r) a) σ := by
  apply ContinuousLinearMap.ext
  intro g
  change r.val ^ (Δ-3) * (z.val * S a σ (Dilation.pull (reciprocalScale r) g)) =
    r.val ^ Δ * z.val * S (Dilation.mesh (reciprocalScale r) a) σ g
  rw [Dilation.raw hS,Real.rpow_sub r.property,show (3:ℝ) = ↑(3:ℕ) by norm_num,
    Real.rpow_natCast,show (reciprocalScale r).val = r.val⁻¹ from rfl,inv_pow,div_eq_mul_inv]
  ring

theorem lattice_law (ν : State) (hS : IsRawField S) (Δ : ℝ) (r a z : Spacing) :
    (law ν S (fun _ => z) a).map (field Δ r) =
      law ν S (fun _ => multiplier Δ r z) (Dilation.mesh (reciprocalScale r) a) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [law,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (field Δ r).continuous.measurable
    ((lattice_scaled hS (fun _ => z)) a).1]
  exact congrArg (fun g => ν.toMeasure.map g) (funext (lattice_field hS Δ r a z))

theorem Wall.transfer (h : Wall A ν hS Q) (hs : Shape A Q Δ k)
    (hu : Tendsto u atTop atTop)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) : A.Transfer ν hS f hup := by
  intro a ha δ hd
  let r : Spacing := ⟨a,ha⟩
  let b i := reciprocal (u i) (hup i)
  let z i := probeUnit ν S f (b i)
  let c i := Dilation.mesh (reciprocalScale r) (b i)
  let w i := multiplier Δ r (z i)
  have hb : Vanishing b := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  have hv : Vanishing c := Equator.Orbit.mesh_vanishing hb
    (u := fun _ => reciprocalScale r) tendsto_const_nhds
  have hl : Tendsto (fun i => law ν S (fun _ => w i) (c i)) atTop (𝓝 Q) := by
    have hq : Q.map (field Δ r) = Q :=
      ProbabilityMeasure.toMeasure_injective (preserves hs.scales r).map_eq
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hc
      (field Δ r).continuous
    rw [hq] at ht
    exact ht.congr fun i => lattice_law ν hS Δ r (b i) (z i)
  filter_upwards [h c w hv hl δ hd] with m hm
  filter_upwards [hm] with i hi
  have he : sample ν hS f (reciprocal (u i) (hup i)) (A.inner a m) =
      observe hS (c i) (w i) (A.inner 1 m) := by
    rw [hs.inner r]
    exact ContinuousMap.ext fun σ => congrArg (A.inner 1 m) (lattice_field hS Δ r (b i) (z i) σ)
  have hw : width (c i).val⁻¹ 1 = width a (u i) := by
    change (a⁻¹ * (u i : ℝ)⁻¹)⁻¹ * (↑(1:ℕ):ℝ) / 4 = _
    rw [mul_inv,inv_inv,inv_inv,Nat.cast_one,mul_one]
    rfl
  rw [he]
  simpa only [Gram,hw] using hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
