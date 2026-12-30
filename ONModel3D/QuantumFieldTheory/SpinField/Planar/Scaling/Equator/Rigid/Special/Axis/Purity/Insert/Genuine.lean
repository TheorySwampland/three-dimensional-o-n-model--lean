module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Approximate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exchange estimate holds for the lattice operator of an arbitrary
physical reading on one side of a vertical plane. Finite matrices approach
that operator strongly after one transfer step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stress.Fixed (IsBoundedObservable Observable prediction)
open Recovery.Plane.Sheet.Mirror.Time (Tested)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole step step_norm atom atom_dense rowOn)
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

local notation "evolve" => Equator.Loop.Time.Light.Plane.forward

variable {ν : ProbabilityMeasure Config}

/-- An operator is determined by its action on later functions. -/
theorem Plays.unique {S S' : Whole ν →L[ℂ] Whole ν} {n : ℕ} {G : Config → ℂ} (h : Plays S n G)
    (h' : Plays S' n G) : S = S' := by
  have hd : (Submodule.span ℂ {v | ∃ F : Factors, F.vector ν = v}).topologicalClosure ≤
      LinearMap.eqLocus (S : Whole ν →ₗ[ℂ] Whole ν) (S' : Whole ν →ₗ[ℂ] Whole ν) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq S.continuous S'.continuous)
    rintro _ ⟨F,rfl⟩
    have hV : Measurable fun σ => (F.value σ : ℂ) :=
      Complex.measurable_ofReal.comp F.value_continuous.measurable
    have hU : Measurable[observed 2 (Stiffness.Markov.upper 0 0)] fun σ => (F.value σ : ℂ) :=
      measurable_observed hV fun σ τ he => congrArg Complex.ofReal
        (Finset.prod_congr rfl fun i _ => F.depends i fun w hw => he w (by
          rw [Set.mem_singleton_iff.mp hw]
          exact (F.plane i).ge))
    have hb := Factors.complex_bounded F.value_continuous
    have hl := (h.later hU).mono (observed_le 2 _) le_rfl
    exact (h.act _ hU hV hb hl (h.later_bounded hb)).trans
      (h'.act _ hU hV hb hl (h.later_bounded hb)).symm
  rw [factors_total] at hd
  exact ContinuousLinearMap.ext fun x => hd Submodule.mem_top

variable (hν : IsFreeBoundaryState betaChi ν) {F : Observable} {r : ℕ}

/-- Moving the ket plane away is evolution before the reading. -/
theorem sandwich_right (hF : IsBoundedObservable F) (hd : DependsOn F (box r : Set Site)) {a b : ℕ}
    (ha : r ≤ a) (hb : r ≤ b) (n : ℕ) :
    sandwich hν hF a (b+n) = sandwich hν hF a b * evolve hν ^ n := by
  have hd' := hd.mono fun _ h => box_band h
  have h₁ := Plays.sandwich hν hF hd' ha (show r ≤ b+n by omega)
  have h₂ := (Plays.sandwich hν hF hd' ha hb).mul (Plays.forward hν n)
  rw [← add_assoc] at h₁
  exact h₁.unique (h₂.congr (funext fun σ => mul_one _))

/-- Moving the bra plane away is evolution after the reading. -/
theorem sandwich_left (hF : IsBoundedObservable F) (hd : DependsOn F (box r : Set Site)) {a b : ℕ}
    (ha : r ≤ a) (hb : r ≤ b) (n : ℕ) :
    sandwich hν hF (n+a) b = evolve hν ^ n * sandwich hν hF a b := by
  have hd' := hd.mono fun _ h => box_band h
  have h₁ := Plays.sandwich hν hF hd' (show r ≤ n+a by omega) hb
  have h₂ := (Plays.forward hν n).mul (Plays.sandwich hν hF hd' ha hb)
  rw [add_assoc] at h₁
  refine h₁.unique (h₂.congr (funext fun σ => ?_))
  rw [one_mul,shift_lift]

theorem step_eq : step hν = evolve hν ^ 2 := (pow_two _).symm

theorem step_pow (n : ℕ) : step hν ^ n = evolve hν ^ (2*n) := by rw [step_eq,pow_mul]

private theorem strong_total {D : Set (Whole ν)} (hd : (Submodule.span ℂ D).topologicalClosure = ⊤)
    (A : ℕ → Whole ν →L[ℂ] Whole ν) (T : Whole ν →L[ℂ] Whole ν) {K : ℝ} (hA : ∀ n, ‖A n‖ ≤ K)
    (h : ∀ x ∈ D, Tendsto (fun n => A n x) atTop (𝓝 (T x))) (x : Whole ν) :
    Tendsto (fun n => A n x) atTop (𝓝 (T x)) := by
  let L : Submodule ℂ (Whole ν) :=
    { carrier := {x | Tendsto (fun n => A n x) atTop (𝓝 (T x))}
      zero_mem' := by simpa only [Set.mem_ofPred_eq,map_zero] using tendsto_const_nhds
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq,map_add] using Tendsto.add hx hy
      smul_mem' := fun c x hx => by
        simpa only [Set.mem_ofPred_eq,map_smul] using Tendsto.const_smul hx c }
  have hK : 0 ≤ K := (norm_nonneg (A 0)).trans (hA 0)
  have he : Equicontinuous (fun n y => A n y) :=
    (LipschitzWith.uniformEquicontinuous _ ⟨K,hK⟩ fun n =>
      (A n).lipschitzWith.weaken (show ‖A n‖₊ ≤ ⟨K,hK⟩ from hA n)).equicontinuous
  have hm := Submodule.topologicalClosure_minimal (t := L) _ (Submodule.span_le.mpr h)
    (he.isClosed_setOfPred_tendsto T.continuous)
  rw [hd] at hm
  exact hm Submodule.mem_top

variable {W : Ultrafilter (ℕ × ℕ)} {i : ℕ} {B : Finset UniqueCFT.Entropy.Sweep.Site}
    {X : Ultra.operators Wave.Layer} {K : ℝ}

/-- Finite matrices approach the lattice operator of a reading. -/
theorem exists_matrices (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (hX : rowOn W X i B)
    (hK : ∀ p, ‖X.val p‖ ≤ K) :
    ∃ T : ℕ → Whole ν →L[ℂ] Whole ν, (∀ n, Edge.Fixed hν B K (T n)) ∧
      ∀ x, Tendsto (fun n => step hν (T n x)) atTop (𝓝 (step hν (Edge.rowWeak ν W i X x))) := by
  obtain ⟨T,hT,h⟩ := Edge.truncations hν hW hX hK
  refine ⟨T,hT,strong_total (atom_dense ν) (fun n => (step hν).comp (T n))
    ((step hν).comp (Edge.rowWeak ν W i X)) (K := K) (fun n => ?_) ?_⟩
  · exact ((step hν).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (step_norm hν)).trans (Edge.Fixed.bound hν (hT n)))
  rintro _ ⟨a,z,rfl⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have he := (Edge.tendsto_budget B).const_mul (4*K)
  rw [mul_zero] at he
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [Edge.avoid a] with n hn
  rw [norm_sub_rev]
  exact Edge.truncated_step_error hν hW hX hK (h n) z hn

variable {hν}

/-- Both orders of a reading and an arbitrary reading of the net. -/
theorem genuine_exchange (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r s R a c : ℕ) (j : Fin 3) (m : ℤ) (side : Bool), r + 3 ≤ s → r + s ≤ R →
      r ≤ a → r ≤ c → 16*R ≤ a+s → 16*R ≤ c+s → j ≠ 0 → 16*(R:ℤ) ≤ (if side then m else -m) →
      ∀ (F : Observable) (hF : IsBoundedObservable F), DependsOn F (box r : Set Site) →
      ∀ (i : ℕ) (B : Finset UniqueCFT.Entropy.Sweep.Site) (X : Ultra.operators Wave.Layer) (K : ℝ),
        0 < K → rowOn W X i B → (∀ p, ‖X.val p‖ ≤ K) →
        (∀ x ∈ B, if side then m + 1 ≤ Equator.Plane.place x j else Equator.Plane.place x j ≤ m - 1) →
        ‖early hν hF (Edge.rowWeak ν W i X) a s c - late hν hF (Edge.rowWeak ν W i X) a s c‖ ≤
            C * K * prediction (below F s - above F s) R ∧
          ‖late hν hF (Edge.rowWeak ν W i X) a s c‖ ≤ C * K * prediction (above F s) R := by
  obtain ⟨C,hC,h⟩ := exchange_bound hν ht
  refine ⟨C,hC,?_⟩
  intro r s R a c j m side hs hR ha hc haR hcR hj hm F hF hd i B X K hK hX hXK hB
  obtain ⟨T,hT,hlim⟩ := exists_matrices hν hW hX hXK
  let G := Edge.rowWeak ν W i X
  have hKc : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hK.ne'
  have hn (n : ℕ) := h r s R a c j m side (by omega) hR ha hc haR hcR hj hm F hF hd
    ((K:ℂ)⁻¹ • T n) ⟨Recovery.Plane.Sheet.Mirror.Assembly.tested_fixed hν (hT n) hK side hj m hB⟩
    ⟨Recovery.Plane.Sheet.Mirror.Assembly.tested_fixed_star hν (hT n) hK side hj m hB⟩
  -- one transfer step stands on the left of the matrix in both orders
  have hs₂ : s = s-2+2 := by omega
  have ha₂ : a+s = a+s-2+2 := by omega
  have he (Y : Whole ν →L[ℂ] Whole ν) (x : Whole ν) : early hν hF Y a s c x =
      sandwich hν hF a (s-2) (step hν (Y ((evolve hν ^ (c+s)) x))) := by
    have hr := sandwich_right hν hF hd ha (show r ≤ s-2 by omega) 2
    rw [← hs₂,← step_eq] at hr
    rw [early,hr]
    rfl
  have hl (Y : Whole ν →L[ℂ] Whole ν) (x : Whole ν) : late hν hF Y a s c x =
      (evolve hν ^ (a+s-2)) (step hν (Y (sandwich hν hF s c x))) := by
    have hp : evolve hν ^ (a+s) = evolve hν ^ (a+s-2) * step hν := by
      conv_lhs => rw [ha₂,pow_add,← step_eq]
    rw [late,hp]
    rfl
  have hel (x : Whole ν) : Tendsto (fun n => early hν hF (T n) a s c x) atTop
      (𝓝 (early hν hF G a s c x)) := by
    simp only [he]
    exact ((sandwich hν hF a (s-2)).continuous.tendsto _).comp (hlim _)
  have hll (x : Whole ν) : Tendsto (fun n => late hν hF (T n) a s c x) atTop
      (𝓝 (late hν hF G a s c x)) := by
    simp only [hl]
    exact ((evolve hν ^ (a+s-2)).continuous.tendsto _).comp (hlim _)
  have hsc (n : ℕ) (x : Whole ν) : early hν hF (T n) a s c x =
      (K:ℂ) • early hν hF ((K:ℂ)⁻¹ • T n) a s c x := by
    simp only [he,smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hKc,one_smul]
  have hsl (n : ℕ) (x : Whole ν) : late hν hF (T n) a s c x =
      (K:ℂ) • late hν hF ((K:ℂ)⁻¹ • T n) a s c x := by
    simp only [hl,smul_apply,map_smul,smul_smul,mul_inv_cancel₀ hKc,one_smul]
  have hp (Y : Observable) (hY : Measurable Y) : 0 ≤ prediction Y R := by
    rw [Stress.Fixed.Construction.prediction_wall hY]
    exact integral_nonneg fun _ => abs_nonneg _
  have h₁ := hp _ ((below_bounded hF s).sub (above_bounded hF s)).1
  have h₂ := hp _ (above_bounded hF s).1
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine le_of_tendsto' ((hel x).sub (hll x)).norm fun n => ?_
    have hd' : early hν hF (T n) a s c x - late hν hF (T n) a s c x = (K:ℂ) •
        ((early hν hF ((K:ℂ)⁻¹ • T n) a s c - late hν hF ((K:ℂ)⁻¹ • T n) a s c) x) := by
      rw [hsc,hsl,sub_apply]
      exact (smul_sub (K:ℂ) (early hν hF ((K:ℂ)⁻¹ • T n) a s c x)
        (late hν hF ((K:ℂ)⁻¹ • T n) a s c x)).symm
    rw [hd',norm_smul,Complex.norm_real,Real.norm_of_nonneg hK.le]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (hn n).1 x) hK.le).trans_eq ?_
    ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine le_of_tendsto' (hll x).norm fun n => ?_
    rw [hsl,norm_smul,Complex.norm_real,Real.norm_of_nonneg hK.le]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (hn n).2 x) hK.le).trans_eq ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
