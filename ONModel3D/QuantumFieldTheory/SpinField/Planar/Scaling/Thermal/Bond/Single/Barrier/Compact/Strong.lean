module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Weak

/-! Strong magnetic convergence along a refining filter. For exterior
predictions a one-sided estimate already implies this convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r B d : ℝ}

def StrongOn (hS : IsRawField S) (f : RealTest) (hu : ∀ i, 0 < u i) (l : Filter ℕ)
    (x : ℕ → Vector ν) (v : Magnetic Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Bond.Test, ‖v - probe Q F‖ < ε ∧
    ∀ᶠ i in l, ‖x i - read ν hS f (reciprocal (u i) (hu i)) F‖ < ε

variable {x y : ℕ → Vector ν} {v : Magnetic Q}

theorem from_strong (hk : l ≤ atTop) (hx : Strong hS f hu x v) :
    StrongOn hS f hu l x v := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := hx ε hε
  exact ⟨F,hF,Filter.Eventually.filter_mono hk hF'⟩

theorem StrongOn.sub (hx : StrongOn hS f hu l x v) (hy : StrongOn hS f hu l y w) :
    StrongOn hS f hu l (fun i => x i-y i) (v-w) := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := hx _ (half_pos hε)
  obtain ⟨G,hG,hG'⟩ := hy _ (half_pos hε)
  refine ⟨F-G, ?_, ?_⟩
  · have he : probe Q (F-G) = probe Q F - probe Q G :=
      map_sub (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) _ _
    rw [he,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans_lt ((add_lt_add hF hG).trans_eq (add_halves ε))
  filter_upwards [hF',hG'] with i hi hj
  have he (δ : Spacing) :
      read ν hS f δ (F-G) = read ν hS f δ F - read ν hS f δ G :=
    map_sub (ContinuousMap.toLp 2 ν.toMeasure ℝ) (sample ν hS f δ F) (sample ν hS f δ G)
  rw [he,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

variable (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : l ≤ atTop)
include hl hk

theorem StrongOn.norm (hx : StrongOn hS f hu l x v) :
    Tendsto (fun i => ‖x i‖) l (𝓝 ‖v‖) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨F,hF,hF'⟩ := hx _ he
  have ht := ((tendsto_read_sq ν hS f hl F).sqrt).mono_left hk
  simp only [Real.sqrt_sq (norm_nonneg _)] at ht
  filter_upwards [hF',Metric.tendsto_nhds.mp ht _ he] with i hi hj
  let z := read ν hS f (reciprocal (u i) (hu i)) F
  have h₁ : dist ‖x i‖ ‖z‖ < ε/3 := (dist_norm_norm_le _ _).trans_lt hi
  have h₂ : dist ‖probe Q F‖ ‖v‖ < ε/3 := (dist_norm_norm_le _ _).trans_lt (by rwa [norm_sub_rev])
  exact (dist_triangle4 _ ‖z‖ ‖probe Q F‖ _).trans_lt
    ((add_lt_add (add_lt_add h₁ hj) h₂).trans_eq (by ring))

theorem StrongOn.inner (hx : StrongOn hS f hu l x v) (hy : StrongOn hS f hu l y w) :
    Tendsto (fun i => ⟪x i,y i⟫_ℝ) l (𝓝 ⟪v,w⟫_ℝ) := by
  have ht := (((hx.norm hl hk).pow 2 |>.add ((hy.norm hl hk).pow 2)).sub
    (((hx.sub hy).norm hl hk).pow 2)).div_const 2
  simp only [norm_sub_sq_real] at ht
  convert ht using 2 <;> ring

theorem close (hν : IsFreeBoundaryState betaChi ν)
    (hw : Weak hS f hu l (fun i => vector ν (X i)) w)
    (h : ∀ δ > (0:ℝ), ∀ᶠ i in l, ‖predicted ν (width 1 (u i)) (X i)‖ ≤
      ‖Outer.predict (1/4) w‖ + δ) :
    StrongOn hS f hu l (fun i => predicted ν (width 1 (u i)) (X i)) (Outer.predict (1/4) w) := by
  intro ε he
  obtain ⟨Y,hY,hy⟩ := Barrier.approximate w (1/4) (half_pos he)
  refine ⟨Y,hy.trans (half_lt_self he),?_⟩
  let v := Outer.predict (1/4) w
  let R := ‖v‖
  have h₁ : R < Real.sqrt (R^2 + (ε/2)^2) :=
    (Real.lt_sqrt (norm_nonneg _)).mpr (lt_add_of_pos_right _ (sq_pos_of_pos (half_pos he)))
  have h₂ := pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : 2 ≠ 0)
  have hh := ((hw Y).const_mul 2).sub ((tendsto_read_sq ν hS f hl Y).mono_left hk)
  have he' : 2 * ⟪w,probe Q Y⟫_ℝ - ‖probe Q Y‖^2 =
      R^2 - ‖Outer.predict (1/4) w - probe Q Y‖^2 := by
    rw [norm_sub_sq_real, Outer.inner (Outer.mem hY)]
    unfold R v
    ring
  rw [he'] at hh
  filter_upwards [h _ (sub_pos.mpr h₁),hh.eventually_const_lt
    (sub_lt_sub_left h₂ (R^2))] with i hi hj
  change ‖predicted ν (width 1 (u i)) (X i)‖ ≤ R + (_ - R) at hi
  rw [add_sub_cancel] at hi
  have ht := (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq
    (Real.sq_sqrt (by positivity))
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [norm_sub_sq_real,Barrier.orthogonal hν hS f (hu i) hY]
  linarith only [ht,hj,sq_pos_of_pos he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
