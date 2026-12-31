module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Regroup products within a single ball before applying the two-box bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured)
open Planar.Stress.Fixed (Observable)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily}
    {p : RealTest} {Λ : Table →ₗ[ℝ] ℝ}

namespace Dual

variable {y : Point 2} {R K : ℝ} {hν : IsFreeBoundaryState betaChi ν}

def LocalBound (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (Λ : Table →ₗ[ℝ] ℝ) (y : Point 2) (R K : ℝ) : Prop :=
  ∀ {M : ℝ} {Z : Table}, Z ∈ Clean (ball 0 R) → Priced hν F p Q Z R M → |Λ (place y Z)| ≤ K*M

theorem LocalBound.product (c : LocalBound hν F p Q Λ y R K) (hQ : Q ∈ clusterLaws ν F p)
    (hR : 0 < R) {n : ℕ} {x : Config 2 n} (hi : Function.Injective x) (hb : ∀ k, x k ∈ ball y R) :
    ∃ ρ > (0:ℝ), ∃ A : ℝ, ∀ {M : Fin n → ℝ} {T : Fin n → Table},
      (∀ k, T k ∈ Clean (ball 0 ρ)) → (∀ k, Priced hν F p Q (T k) ρ (M k)) →
      |Λ (∏ k, place (x k) (T k))| ≤ A * ∏ k, M k := by
  obtain ⟨d,hd,hsep,_⟩ := exists_apart (R₀ := -1) hi
    (fun k => show 10*(-1:ℝ) < ‖x k‖ by linarith only [norm_nonneg (x k)])
  let v (k) := x k - y
  have hm : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ k, ‖v k‖ + 4*ρ < R := by
    refine eventually_all.mpr fun k => ?_
    have hh : ‖v k‖ < R := by unfold v; rw [← dist_eq_norm]; exact hb k
    filter_upwards [Ioo_mem_nhdsGT (show 0 < (R-‖v k‖)/4 by linarith)] with ρ hρ
    linarith only [hρ.2]
  obtain ⟨ρ,hρ,hv⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hd)).and hm).exists
  obtain ⟨C,_,hp⟩ := Mobius.Table.product hν
  refine ⟨ρ,hρ.1,K*C^n,fun {M T} hc ht => ?_⟩
  have hs (i j) (hij : i ≠ j) : 10*(ρ+ρ) < dist (v i) (v j) := by
    rw [show dist (v i) (v j) = dist (x i) (x j) by unfold v; rw [dist_sub_right]]
    linarith only [hsep i j hij,hρ.2]
  have h₁ := hp hQ v (fun _ => ρ) M T hR (fun _ => hρ.1) hc hs hv ht
  have h₂ : ∏ k, place (v k) (T k) ∈ Clean (ball 0 R) := by
    refine clean_mono (Set.iUnion_subset fun k w hw => ?_)
      (clean_prod (V := fun k => ball (v k) ρ) (fun k => place_ball (hc k))
        (fun i j hij => ball_disjoint_ball (by linarith only [hs i j hij,hρ.1])))
    rw [mem_ball_zero_iff]
    rw [mem_ball,dist_eq_norm] at hw
    have hh := norm_add_le (w-v k) (v k)
    rw [sub_add_cancel] at hh
    linarith only [hh,hw,hv k,hρ.1]
  have h₃ := c h₂ h₁
  rw [map_prod] at h₃
  simp only [place_place,v,sub_add_cancel,← mul_assoc] at h₃
  exact h₃

theorem LocalBound.monic_tendsto {hν : IsFreeBoundaryState betaChi ν} (hS : IsRawField F) (hp : p ≠ 0)
    (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (c : LocalBound hν F p Q Λ y R K) (hR : 0 < R) {I : Type*} {l : Filter I} {n : ℕ} (i : Fin n → Fin 2) {x : I → Config 2 n}
    {x₀ : Config 2 n} (hx : Tendsto x l (𝓝 x₀)) (hi : Function.Injective x₀) (hb : ∀ k, x₀ k ∈ ball y R) :
    Tendsto (fun a => Λ (monic i (x a))) l (𝓝 (Λ (monic i x₀))) := by
  classical
  obtain ⟨ρ,hρ,K₀,hbound₀⟩ := c.product hQ hR hi hb
  obtain ⟨M,h₀,hM,hh₀,hspin⟩ := spin_shift_of_fixed hν hS hp hw hQ hs s hΔ hρ
  obtain ⟨A,hA,hleg⟩ := leg_priced hν hS hp hQ hρ
  let h (a : I) (k : Fin n) : Point 2 := x a k - x₀ k
  have hh (k) : Tendsto (fun a => h a k) l (𝓝 0) := by
    have := (((continuous_apply k).tendsto x₀).comp hx).sub_const (x₀ k)
    rwa [sub_self] at this
  let D (a : I) (k : Fin n) : Table := MvPolynomial.X (i k,h a k) - MvPolynomial.X (i k,0)
  let W (a : I) (S : Finset (Fin n)) (k : Fin n) : Table := if k ∈ S then D a k else MvPolynomial.X (i k,0)
  let B (a : I) (S : Finset (Fin n)) (k : Fin n) : ℝ := if k ∈ S then M*‖h a k‖^(1/2:ℝ) else A
  have hexp (a : I) : Λ (monic i (x a)) =
      ∑ S ∈ Finset.univ.powerset, Λ (∏ k, place (x₀ k) (W a S k)) := by
    rw [← map_sum]
    congr 1
    have h₁ : monic i (x a) = ∏ k, (place (x₀ k) (D a k) + place (x₀ k) (MvPolynomial.X (i k,0))) := by
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← map_add,sub_add_cancel,place_leg,sub_add_cancel]
    rw [h₁,Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h₂ (k) : place (x₀ k) (W a S k) = if k ∈ S then place (x₀ k) (D a k) else
        place (x₀ k) (MvPolynomial.X (i k,0)) := apply_ite _ _ _ _
    simp only [h₂]
    rw [Finset.prod_ite]
    refine congrArg₂ (· * ·) (Finset.prod_congr ?_ fun _ _ => rfl) (Finset.prod_congr ?_ fun _ _ => rfl)
    · ext k; simp
    · ext k; simp
  have hsmall : ∀ᶠ a in l, ∀ k, ‖h a k‖ ≤ h₀ ∧ ‖h a k‖ < ρ := by
    refine eventually_all.mpr fun k => ?_
    have h₁ := (hh k).norm
    rw [norm_zero] at h₁
    filter_upwards [h₁.eventually_le_const hh₀,h₁.eventually_lt_const hρ] with a h₂ h₃ using ⟨h₂,h₃⟩
  have hbound (S : Finset (Fin n)) : ∀ᶠ a in l, |Λ (∏ k, place (x₀ k) (W a S k))| ≤ K₀ * ∏ k, B a S k := by
    filter_upwards [hsmall] with a ha
    refine hbound₀ (M := B a S) (T := W a S) (fun k => ?_) fun k => ?_
    · unfold W
      split_ifs
      · exact Submodule.sub_mem _ (clean_leg _ (mem_ball_zero_iff.mpr (ha k).2)) (clean_leg _ (mem_ball_self hρ))
      · exact clean_leg _ (mem_ball_self hρ)
    · unfold W B
      split_ifs
      · exact hspin _ _ (ha k).1
      · exact hleg _
  have hzero (S : Finset (Fin n)) (hS : S.Nonempty) : Tendsto (fun a => Λ (∏ k, place (x₀ k) (W a S k))) l (𝓝 0) := by
    have h₁ (k) : Tendsto (fun a => B a S k) l (𝓝 (if k ∈ S then 0 else A)) := by
      unfold B
      split_ifs
      · have h₂ := ((hh k).norm.rpow_const (p := (1/2:ℝ)) (Or.inr (by norm_num))).const_mul M
        rwa [norm_zero,Real.zero_rpow (by norm_num),mul_zero] at h₂
      · exact tendsto_const_nhds
    have h₂ := (tendsto_finsetProd Finset.univ fun k _ => h₁ k).const_mul K₀
    obtain ⟨k,hk⟩ := hS
    have hz : (∏ k, if k ∈ S then (0:ℝ) else A) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_left hk)
    rw [hz,mul_zero] at h₂
    exact squeeze_zero_norm' (hbound S) h₂
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin n)).powerset
    (f := fun S a => Λ (∏ k, place (x₀ k) (W a S k)))
    (a := fun S => if S = ∅ then Λ (monic i x₀) else 0) (x := l) fun S _ => by
      by_cases hS : S = ∅
      · subst hS
        rw [ite_eq_left rfl]
        refine tendsto_const_nhds.congr fun a => ?_
        congr 1
        refine Finset.prod_congr rfl fun k _ => ?_
        change MvPolynomial.X (i k,x₀ k) = place (x₀ k) (if k ∈ (∅ : Finset (Fin n)) then D a k else MvPolynomial.X (i k,0))
        rw [ite_eq_right (Finset.notMem_empty k),place_leg,zero_add]
      · rw [ite_eq_right hS]
        exact hzero S (Finset.ne_empty_iff_nonempty.mp hS)
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.empty_mem_powerset _)] at hlim
  exact hlim.congr fun a => (hexp a).symm

/-- The functional is continuous along converging tables. -/
theorem LocalBound.tendsto {hν : IsFreeBoundaryState betaChi ν} (hS : IsRawField F) (hp : p ≠ 0)
    (hw : ∀ t, Equator.Orbit.timeAct p t Q = Q) (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (c : LocalBound hν F p Q Λ y R K) (hR : 0 < R) {I : Type*} {l : Filter I} {T : I → Table} {T₀ : Table} {V : Set (Point 2)}
    (hT : Converges l T T₀ V) (hV : V ⊆ ball y R) : Tendsto (fun a => Λ (T a)) l (𝓝 (Λ T₀)) := by
  obtain ⟨J,_,n,i,a,a₀,x,x₀,h₁,h₂,ha,hx,hi,hmem⟩ := hT
  have h₃ := tendsto_finsetSum Finset.univ fun j _ =>
    (ha j).mul (c.monic_tendsto hS hp hw hQ hs s hΔ hR (i j) (hx j) (hi j) fun k => hV (hmem j k))
  rw [h₂,map_sum]
  simp only [map_smul,smul_eq_mul]
  refine h₃.congr fun q => ?_
  rw [h₁,map_sum]
  simp only [map_smul,smul_eq_mul]

end Dual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
