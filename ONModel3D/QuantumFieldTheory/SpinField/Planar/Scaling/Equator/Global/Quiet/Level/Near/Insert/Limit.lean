module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Insert.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Dyson.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first empty angle supplies a bounded exterior operator.
Obtain it on the entire approximants, then pass to the physical
background. The norm bound is fixed before this limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert

open Critical Filter MeasureTheory Real Perturb UniqueCFT.Modular
open Planar.Recovery.Plane (space)
open Dyson (Valid Evolution density)
open NormedSpace (normalize norm_normalize)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω η x : H} {K a δ : ℝ}

def Within (M : VonNeumannAlgebra H) (η x : H) (K δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y ∈ M.commutant, ‖Y‖ ≤ K ∧ ‖x-Y η‖ ≤ δ+ε

theorem within_limit {y z : ℕ → H} (hy : Tendsto y atTop (𝓝 x)) (hz : Tendsto z atTop (𝓝 η))
    (h : ∀ n, Within M (z n) (y n) K δ) : Within M η x K δ := by
  intro ε hε
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hy).add
    ((tendsto_iff_norm_sub_tendsto_zero.mp hz).const_mul K)
  rw [mul_zero,add_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  obtain ⟨Y,hY,hb,he⟩ := h n _ (half_pos hε)
  refine ⟨Y,hY,hb,?_⟩
  have ha := norm_sub_le_norm_sub_add_norm_sub x (y n) (Y η)
  have hc := norm_sub_le_norm_sub_add_norm_sub (y n) (Y (z n)) (Y η)
  rw [norm_sub_rev x (y n)] at ha
  rw [← map_sub] at hc
  linarith only [ha,hc,he,hn,Y.le_of_opNorm_le hb (z n-η)]

variable {ι : Type} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {A W : ℂ → H →L[ℂ] H} {V : ι → ℂ → H →L[ℂ] H} {i j : ι}
    {c : ι → ℝ} {l : List (ℝ × ι)}

theorem path_within (T : Twist h h' (fun z => -V i z) A W)
    (hV : ∀ j, Orbit h h' (V j)) (hb : ∀ j, ‖V j 0‖ ≤ c j)
    (hΩ : ‖Ω‖ = 1) (hl : Ordered ((a,j)::l)) (hs : ∀ p ∈ (a,j)::l, c p.2 ≤ 1)
    (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ) :
    let y := A (π * Complex.I) Ω
    Within M (normalize y) (K • (‖y‖⁻¹ • path V Ω i A W ((a,j)::l) π []))
      (K*(K/δ)^(1/(a/π))) δ := by
  intro y ε hε
  obtain ⟨g,_,_⟩ := shifted T hV hΩ
  have hg : Cyclic M.commutant.commutant (normalize y) := by
    rw [VonNeumannAlgebra.commutant_commutant]
    exact g
  have hn : ‖normalize y‖ ≤ 1 := (norm_normalize (T.vector_ne_zero hΩ _)).le
  suffices hh : ∃ Y ∈ M.commutant, ‖Y‖ ≤ K*(K/δ)^(1/(a/π)) ∧
      ‖K • (‖y‖⁻¹ • path V Ω i A W ((a,j)::l) π []) - Y (normalize y)‖ ≤ δ by
    obtain ⟨Y,hY,hb',he⟩ := hh
    exact ⟨Y,hY,hb',he.trans (le_add_of_nonneg_right hε.le)⟩
  refine exists_near_of_power hg hn hK (div_pos ha pi_pos) hδ fun v hv => ?_
  rw [← Complex.coe_smul K,inner_smul_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hK.le]
  refine mul_le_mul_of_nonneg_left ((pairing T hV hb hΩ hl v).trans ?_) hK.le
  have hm := rpow_nonneg (sight_nonneg M.commutant (normalize y) v) (a/π)
  have hu := rpow_nonneg (norm_nonneg v) (1-a/π)
  refine (mul_le_of_le_one_left (mul_nonneg hu hm)
    (light (fun k => (norm_nonneg _).trans (hb k)) hs)).trans ?_
  exact mul_le_of_le_one_left hm (rpow_le_one (norm_nonneg _) hv
    (sub_nonneg.mpr ((div_le_one pi_pos).mpr (hl.1 _ (List.mem_cons_self ..)).2)))

variable {Q : FieldLaw 2} {J : space Q →ₗᵢ[ℂ] H} {X : ι → Field 2 → ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

theorem response_within (hX : ∀ k, TraceAction M J (c k) (X k))
    (hΩ : J (Planar.Recovery.Plane.vacuum Q) = Ω)
    (hg : AngleReach J (standard h h') ht)
    (hl : Ordered ((a,j)::l)) (hs : ∀ p ∈ (a,j)::l, c p.2 ≤ 1)
    (hp : ∀ p ∈ (a,j)::l, p.1 < π)
    (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ)
    (he : MemLp (fun w => exp (Dyson.sweep ht (Dyson.reading (hX i)) w)) 2 Q.toMeasure)
    (hy : J (expVector he) ≠ 0) :
    let y := J (expVector he)
    Within M (normalize y) (K • (‖y‖⁻¹ • response hX ((a,j)::l) i ht π []))
      (K*(K/δ)^(1/(a/π))) δ := by
  intro y
  have hn : ‖Ω‖ = 1 := by rw [← hΩ,J.norm_map,Planar.Recovery.Plane.norm_vacuum]
  obtain ⟨_,V,_,hv,_,hw⟩ := traceWord_approx hX hΩ hg
  choose A W T using fun n => Dyson.negative_twist (hv n i).1 (hv n i).2.2
  have hu {m : List (ℝ × ι)} (hm : Ordered m) (hs : ∀ p ∈ m, c p.2 ≤ 1)
      (hp : ∀ p ∈ m, p.1 < π) :
      Tendsto (fun n => path (V n) Ω i (A n) (W n) m π []) atTop (𝓝 (response hX m i ht π [])) :=
    Evolution.tendsto (fun n => evolution (T n) (fun k => (hv n k).1)
      (fun k => (hv n k).2.1) hn.le hm hs) (response_evolution hX m i ht hs)
      (fun {_ k} hk => hw _ (ordered i hm hk.order) (below i hp hk)) Valid.full
  have hm := hu (m := []) ⟨by simp,by simp⟩ (by simp) (by simp)
  have h₀ : response hX [] i ht π [] = y := by
    refine Dyson.realize_eq J he ?_
    filter_upwards [mask_ae hX [] (density ht (hX i) π []),Dyson.density_ae ht (hX i) π []]
      with w hm hd
    rw [hm,hd,show angleProduct X [] w = 1 from rfl,one_mul,
      show Dyson.factor (X i) [] w = 1 from rfl,mul_one]
    rfl
  rw [h₀] at hm
  have ht' : Tendsto (fun n => A n (π * Complex.I) Ω) atTop (𝓝 y) := by
    simpa only [path,start,combine_nil,orbitWord,orbitProduct,List.map_nil,List.prod_nil,
      one_apply_eq_self] using hm
  have hi := ht'.norm.inv₀ (norm_ne_zero_iff.mpr hy)
  exact within_limit ((hi.smul (hu hl hs hp)).const_smul K) (hi.smul ht')
    (fun n => path_within (T n) (fun k => (hv n k).1) (fun k => (hv n k).2.1)
      hn hl hs ha hK hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Insert
end
