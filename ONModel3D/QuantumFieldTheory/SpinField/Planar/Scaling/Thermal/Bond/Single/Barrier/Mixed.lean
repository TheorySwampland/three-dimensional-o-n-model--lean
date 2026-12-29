module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Residual

/-! An overlap can be measured without resampling either factor:
the first is one true heat bond, and the other is a bounded exterior
test. Only the latter approximates the target magnetic vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Collision (HasProducts)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {Δ ε : ℝ}
    {X : ℕ → Pulse} {v : Magnetic Q} {hQ : HasProducts Q}

def Observed (ν : State) (hS : IsRawField S) (f : RealTest)
    {Q : FieldLaw 2} (v : Magnetic Q) : Prop :=
  ∀ (u : ℕ → ℕ) (hu : ∀ i, 0 < u i), StrictMono u →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q →
    ∀ δ > (0:ℝ), ∃ Y : Test, Outside (1/4) Y ∧ ‖v - probe Q Y‖ < δ ∧
      ∃ᶠ i in atTop, 1 - δ ≤ |mixed ν hS f (u i) (hu i) 1 0 Y|

theorem mixed_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    {Y : Test} (ho : Outside (1/4) Y) {n : ℕ} (hn : 0 < n) :
    mixed ν hS f n hn 1 0 Y =
      ⟪direction ν (width 1 n) 0, read ν hS f (reciprocal n hn) Y⟫_ℝ := by
  symm
  refine inner_read_eq hν hn 0 ?_
  rw [move_zero]
  exact fixed ν hS f hn ho

theorem overlap_close (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    {Y : Test} (ho : Outside (1/4) Y) (Z : Pulse) {n : ℕ} (hn : 0 < n) :
    |overlap ν hS f Z n hn - mixed ν hS f n hn 1 0 Y| ≤
      ‖lattice ν hS f Z n hn - read ν hS f (reciprocal n hn) Y‖ := by
  rw [overlap_eq hν,mixed_eq hν hS f ho,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_direction hν,one_mul])

theorem Observed.saturated (ho : Observed ν hS f v)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (sc : Scales Q Δ) (hx : Shrinks X)
    (hv : Tendsto (fun m => Outer.predict (1/4) ((X m).value hQ)) atTop (𝓝 v)) :
    Saturated ν hS f Q X := by
  intro u hu ht hl δ hd
  have he : 0 < δ/3 := by positivity
  obtain ⟨Y,hY,hy,hm⟩ := ho u hu ht hl _ he
  have hs := sequence (hQ := hQ) hν hS hf ht.tendsto_atTop hl sc hx
  apply Eventually.frequently
  filter_upwards [hs,Metric.tendsto_nhds.mp hv _ he] with m hp h'
  have hc : ‖Outer.predict (1/4) ((X m).value hQ) - probe Q Y‖ < δ/3 + δ/3 := by
    rw [← dist_eq_norm] at hy ⊢
    exact (dist_triangle _ v _).trans_lt (add_lt_add h' hy)
  have hw := ((hp.sub (strong_read hS f hu ν Q Y)).norm hl.1).eventually_lt_const hc
  refine (hm.and_eventually hw).mono fun i hi => ?_
  have hr := (abs_sub_abs_le_abs_sub
    (mixed ν hS f (u i) (hu i) 1 0 Y) (overlap ν hS f (X m) (u i) (hu i))).trans
    ((abs_sub_comm _ _).trans_le (overlap_close hν hS f hY _ _))
  linarith only [hr, hi.1, hi.2]

theorem Observed.residual (ho : Observed ν hS f v)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (sc : Scales Q Δ) (hx : Shrinks X)
    (hv : Tendsto (fun m => Outer.predict (1/4) ((X m).value hQ)) atTop (𝓝 v))
    (hn : ‖v‖ = 1) : Residual ν hS f Q X :=
  (ho.saturated hν hf sc hx hv).residual hν hf sc hx hv hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
