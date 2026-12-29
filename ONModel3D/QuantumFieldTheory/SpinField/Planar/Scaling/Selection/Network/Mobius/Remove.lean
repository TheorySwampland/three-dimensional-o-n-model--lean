module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The complete elimination step for magnetic tables in the small ball. A
field may sit at the center of the elimination, which is the case at
every inserted point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius)
open Equator.Rigid (normalizedKernel Measured)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (Label realize low step rows decay kernel size invert column_bound dual_bound gram)
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ M N r : ℝ} {X : Table}
    {κ : Type} [Fintype κ]

/-- Subtract a bounded combination of fixed tables. -/
theorem Moved.subtract {c : Point 2} {f : κ → Table} {A b : κ → ℝ}
    (hX : Moved hν F p Q Δ X c r M) (hf : ∀ i, Moved hν F p Q Δ (f i) c r (A i))
    (hA : ∀ i, 0 ≤ A i) (hb : ∀ i, |b i| ≤ N) :
    Moved hν F p Q Δ (X - ∑ i, b i • f i) c r (M + N * ∑ i, A i) := by
  classical
  have hs (s : Finset κ) : Moved hν F p Q Δ (∑ i ∈ s, (-b i) • f i) c r (∑ i ∈ s, N * A i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Moved.zero
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      refine (((hf i).smul _).mono ?_).add ih
      rw [abs_neg]
      exact mul_le_mul_of_nonneg_right (hb i) (hA i)
  have h := hX.add (hs Finset.univ)
  rw [← Finset.mul_sum] at h
  have he : X - ∑ i, b i • f i = X + ∑ i, (-b i) • f i := by
    rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (neg_smul _ _).symm)
  rwa [he]

variable [FiniteDimensional ℝ (low Q Δ 44)] (e : OrthonormalBasis κ ℝ (low Q Δ 44))

theorem coef_limit (sys : Letter.Packet.Field.Radial.System Q Δ) (c : κ → Inside →₀ ℝ)
    (d : κ → Outside →₀ ℝ) (hX : X ∈ Clean (Ball 0 unit)) (i : κ) :
    Tendsto (fun a => coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i
      (push (nudge a) (fun _ => 1) X)) atTop
        (𝓝 (coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i X)) := by
  have hs := symmetric sys.geometry.conformal
  refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  have hg : act Δ (sphere 0 1 one_pos) (tab (d j)) ∈ Clean (Outer 0 1) := by
    refine clean_mono ?_ (clean_act _ (clean_tab (r := 1) (by norm_num) (d j)) fun h => h.1 rfl)
    rintro _ ⟨x,hx,rfl⟩
    exact sphere_inner one_pos hx
  have hd : Disjoint (Outer 0 1) (Ball 0 unit) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₁ : 1 < radius (x - 0) := hx
    have h₂ : radius (x - 0) < unit := hy
    have h₃ : unit ≤ 1/1024 := le_rfl
    linarith only [h₁,h₂,h₃]
  refine (((Converges.const (l := atTop) hg).mul (nudge_limit hX).1 hd).value
    (K := fun _ => normalizedKernel Q) ?_ (fun _ => hs) hs)
  exact fun n i x x₀ hx ht => (sys.geometry.continuous n i x₀ hx).tendsto.comp ht

/-- The complete elimination step. The input is any table in the small
ball, a field may sit at the center. The coefficients are correlations. -/
theorem remove (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hw : Measured ν F p) (hQ : Q ∈ clusterLaws ν F p)
    (sys : Letter.Packet.Field.Radial.System Q Δ) :
    ∃ (c : κ → Inside →₀ ℝ) (A₀ : ℝ), 0 ≤ A₀ ∧ ‖realize e c Q Δ‖ ≤ 2 ∧
      ∀ᶠ B : ℕ in atTop, ∃ d : κ → Outside →₀ ℝ,
        ‖(adjoint (realize e d Q Δ)).comp (realize e c Q Δ) - 1‖ ≤ 1/4 ∧
        ∀ {X : Table} {M : ℝ}, X ∈ Clean (Ball 0 unit) → Moved hν F p Q Δ X 0 unit M →
          let Z := cut (normalizedKernel Q) Δ (gate e c d) (fun i => tab (c i))
            (fun j => tab (d j)) X
          Z ∈ Clean (Ball 0 unit) ∧ Moved hν F p Q Δ Z 0 unit (A₀*M) ∧
            Moved hν F p Q Δ Z 0 (B*unit) (((B:ℝ)⁻¹)^20 * M) := by
  have hu := unit_pos
  have hu₁ : unit ≤ 1/1024 := le_rfl
  have hK := sys.geometry.conformal
  obtain ⟨c,_,hf⟩ := rows e (Template.dense_of_cluster hν hS hp hQ sys
    (show 0 < unit/4 by positivity) (show unit/4 < unit/2 by linarith only [hu])
    (show unit/2 < 1 by linarith only [hu₁])) zero_lt_one
  have hfc := column_bound hf
  have hfin (i) : tab (c i) ∈ Clean (Ball 0 unit) :=
    clean_mono (inner_ball 0 unit) (clean_tab (r := unit) (by linarith only [hu]) (c i))
  choose A hA using fun i => moved_exists (hν := hν) hS hp hw hQ sys.geometry.pair (hfin i)
  have hA' (i) : 0 ≤ A i := (hA i).nonneg hu hQ
  obtain ⟨C₁,hC₁,h₁⟩ := state_limit hν
  obtain ⟨C₂,hC₂,h₂⟩ := controlled hν
  have hsum : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA' i
  let A₀ := 1 + 4*C₁ * ∑ i, A i
  have hA₀ : 0 ≤ A₀ := by unfold A₀; positivity
  let K₁ := 9*C₁ * (C₂*A₀)
  have hK₁ : 0 ≤ K₁ := by unfold K₁; positivity
  refine ⟨c,A₀,hA₀,hfc,?_⟩
  filter_upwards [contraction_values hν (Δ := Δ) hS hp hQ (A₀ := A₀) hK₁,eventually_ge_atTop 2]
    with B hB hB₂
  have hB' : (2:ℝ) ≤ B := by exact_mod_cast hB₂
  have hBpos : (0:ℝ) < B := by linarith only [hB']
  let δ := ((B:ℝ)^44)⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/8 := by
    rw [show (1/8:ℝ) = 8⁻¹ by norm_num]
    refine inv_anti₀ (by norm_num) ((show (8:ℝ) ≤ 2^44 by norm_num).trans ?_)
    exact pow_le_pow_left₀ (by norm_num) hB' 44
  obtain ⟨d,_,hd⟩ := rows e (Template.dense_of_cluster hν hS hp hQ sys
    (show (0:ℝ) < 1/4 by norm_num) (show (1:ℝ)/4 < 1/2 by norm_num) (by norm_num)) hδ
  obtain ⟨he,hg⟩ := dual_bound hd (hδ'.trans (by norm_num))
  have hm := gram (by assumption) hfc (he.trans hδ')
  obtain ⟨hunit,hi⟩ := invert (hm.trans (by norm_num : (1:ℝ)/4 ≤ 1/2))
  refine ⟨d,hm,?_⟩
  intro X M hX hM Z
  have hM₀ := hM.nonneg hu hQ
  let Y (a : ℕ) := push (nudge a) (fun _ => 1) X
  let b := fun i => coef (normalizedKernel Q) Δ (gate e c d) (fun j => tab (d j)) i
  obtain ⟨hlim,hclean⟩ := nudge_limit hX
  have hG : ‖reader e c d‖ ≤ 4 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul hi hg (norm_nonneg (adjoint (realize e d Q Δ))) (by norm_num)).trans
      (by norm_num)
  have hone : Inner (0 : Point 2) unit ⊆ Inner 0 1 := inner_mono (by linarith only [hu₁])
  have hcoef (i) : |b i X| ≤ 4*(C₁*M) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    refine le_of_tendsto (coef_limit e sys c d hX i).abs ?_
    filter_upwards [hclean,h₁ hS hp hQ sys hX hM (η/4) (by positivity)] with a ha hn
    rw [coef_reader e hK c d (clean_mono hone ha) i]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.1,one_mul]
    refine ((reader e c d).le_opNorm _).trans ((mul_le_mul hG hn (norm_nonneg _)
      (by norm_num)).trans_eq ?_)
    ring
  have hZ : Z ∈ Clean (Ball 0 unit) := sub_mem hX (Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (hfin i))
  have hZM : Moved hν F p Q Δ Z 0 unit (A₀*M) := by
    refine (hM.subtract hA hA' hcoef).mono (le_of_eq ?_)
    unfold A₀
    ring
  refine ⟨hZ,hZM,?_⟩
  let W (a : ℕ) := cut (normalizedKernel Q) Δ (gate e c d) (fun i => tab (c i))
    (fun j => tab (d j)) (Y a)
  have hWlim : Converges atTop W Z (Ball 0 unit) := by
    have hs := Converges.sum (l := atTop) (V := Ball 0 unit) Finset.univ
      (T := fun i a => (-b i (Y a)) • tab (c i)) (T₀ := fun i => (-b i X) • tab (c i))
      fun i _ => (Converges.const (hfin i)).smul (coef_limit e sys c d hX i).neg
    have h := hlim.add hs
    have hform (X : Table) : X + ∑ i, (-b i X) • tab (c i) =
        cut (normalizedKernel Q) Δ (gate e c d) (fun i => tab (c i)) (fun j => tab (d j)) X := by
      rw [cut,sub_eq_add_neg,← Finset.sum_neg_distrib]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => neg_smul _ _)
    rw [hform] at h
    have hfun : W = fun a => Y a + ∑ i, (-b i (Y a)) • tab (c i) :=
      funext fun a => (hform (Y a)).symm
    rw [hfun]
    exact h
  have hWe : ∀ᶠ a in atTop, W a ∈ Clean (Inner 0 unit) ∧ W a = erase e c (reader e c d) (Y a) := by
    filter_upwards [hclean] with a ha
    have h := cut_erase e hK c d (clean_mono hone ha)
    refine ⟨?_,h⟩
    change cut _ _ _ _ _ _ ∈ _
    rw [h]
    exact clean_erase (r := unit) e (by linarith only [hu]) c (reader e c d) ha
  refine hB hM₀ hδ.le (le_of_eq (mul_inv_cancel₀ (by positivity))) hZ hZM ?_
  intro h S cr
  obtain ⟨g,t,hg₀,hgf,hgt,hpair⟩ := crossing_pair hν hS hp hQ hK cr
  have hSpos := cr.positive
  have hSlow : 4 ≤ S := by
    have := cr.low
    unfold unit at this
    linarith only [this]
  have hhf : Far h 0 unit 64 := cr.far.relax hu le_rfl (by linarith only [hSlow,hu₁])
  have hgf' : Far g 0 unit 64 := hgf.relax hu le_rfl (by linarith only [hu])
  have hw₁ := Motion.weight_pos hhf.center
  have hw₂ := Motion.weight_pos hgf.center
  let L := fun T => value (normalizedKernel Q) (act Δ h T * reflect (h.weight 0 * S) (act Δ h T))
  let P := fun T => value (normalizedKernel Q) (act Δ g T * reflect t (act Δ g T))
  have hL : Tendsto (fun a => L (W a)) atTop (𝓝 (L Z)) :=
    reflected_tendsto sys hWlim h hhf.pole_off (image_apart hhf cr.center (by
      nlinarith only [mul_le_mul_of_nonneg_left hSlow hw₁.le,mul_le_mul_of_nonneg_left hu₁ hw₁.le,hw₁]))
  have hP : Tendsto (fun a => P (W a)) atTop (𝓝 (P Z)) :=
    reflected_tendsto sys hWlim g hgf'.pole_off (image_apart hgf' hg₀ (by
      linarith only [hgt,mul_pos hw₂ hu]))
  have hPZ : P Z ≤ (C₂*(A₀*M))^2 :=
    (h₂ hS hp hQ (mul_pos two_pos (mul_pos hw₂ hu)) (act_inside g hZ hgf' hg₀)
      (hZM g hg₀ hgf)).2 _ (by linarith only [hgt])
  let τ := δ + (2/S)^44
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have ht : UnitRadius (2/S) := ⟨by positivity,(div_le_one hSpos).mpr (by linarith only [hSlow])⟩
  have key (η : ℝ) (hη : 0 < η) : L Z^2 ≤ (τ * (9*(C₁*M+η)))^2 * ((C₂*(A₀*M))^2 + η) := by
    refine le_of_tendsto (hL.pow 2) ?_
    filter_upwards [hclean,hWe,h₁ hS hp hQ sys hX hM η hη,
      hP.eventually_le_const (hPZ.trans_lt (lt_add_of_pos_right _ hη))] with a ha hWa hn hPa
    refine (hpair hWa.1).trans (mul_le_mul ?_ hPa ?_ (sq_nonneg _))
    · rw [sphere_state hK sys.geometry.bounded (half_pos hSpos) (by linarith only [hSlow])
        (clean_mono hone hWa.1),inv_div]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have hst := state_erase hK (by linarith only [hu₁] : unit/2 ≤ 1) c
        (adjoint (realize e d Q Δ)) ((adjoint (realize e d Q Δ)).comp (realize e c Q Δ))⁻¹ʳ (Y a)
        (e := e)
      change state _ Δ (erase e c (reader e c d) (Y a)) = _ at hst
      rw [hWa.2,hst]
      have h₃ := decay sys (by norm_num : (0:ℝ) ≤ 44) ht he
        (kernel hunit (state (normalizedKernel Q) Δ (Y a)))
      rw [Real.rpow_ofNat] at h₃
      refine h₃.trans (mul_le_mul_of_nonneg_left ?_ hτ)
      exact ((Renew.remainder _ _ _).le_of_opNorm_le (size hfc hg hi) _).trans
        (mul_le_mul_of_nonneg_left hn (by norm_num))
    · have hin := act_inside (Δ := Δ) g (clean_mono (inner_ball 0 unit) hWa.1) hgf' hg₀
      exact positive_below hν hS hp hQ hin (below (by linarith only [hgt,mul_pos hw₂ hu]))
  have hlimit : Tendsto (fun η : ℝ => (τ * (9*(C₁*M+η)))^2 * ((C₂*(A₀*M))^2 + η)) (𝓝[>] 0)
      (𝓝 ((τ * (9*(C₁*M)))^2 * (C₂*(A₀*M))^2)) := by
    have hc : Continuous fun η : ℝ => (τ * (9*(C₁*M+η)))^2 * ((C₂*(A₀*M))^2 + η) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  have hfinal : L Z^2 ≤ (τ * (9*(C₁*M)))^2 * (C₂*(A₀*M))^2 :=
    ge_of_tendsto hlimit (by filter_upwards [self_mem_nhdsWithin] with η hη using key η hη)
  refine le_of_sq_le_sq (hfinal.trans_eq ?_) (by positivity)
  unfold K₁ τ
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
