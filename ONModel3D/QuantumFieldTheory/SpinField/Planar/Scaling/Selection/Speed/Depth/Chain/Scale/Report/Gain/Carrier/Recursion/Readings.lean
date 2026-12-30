module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Past
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.State
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! Choose finitely many tests of the past. It suffices for the entire
test family to determine the low readings at its endpoint. The tests
can decay at different rates, since the slow past is bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Real Finset
open scoped Classical

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I J : Type*} [Fintype I]

private theorem finite_readings (L : J → (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ s : Finset J, ∀ x, (∀ j ∈ s, L j x = 0) → ∀ j, L j x = 0 := by
  let N (s : Finset J) := LinearMap.ker (LinearMap.pi fun j : s => L j.val)
  have mem (s : Finset J) (x : I → ℝ) : x ∈ N s ↔ ∀ j ∈ s, L j x = 0 := by
    rw [show N s = _ from rfl,LinearMap.mem_ker]
    exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun j => h _ j.property⟩
  let d (s) := Module.finrank ℝ (N s)
  have hex : ∃ n, ∃ s, d s = n := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hex
  have hmin (t) : d s ≤ d t := hs.le.trans (Nat.find_min' hex ⟨t,rfl⟩)
  refine ⟨s,fun x hx j => ?_⟩
  have hle : N (insert j s) ≤ N s := fun z hz =>
    (mem s z).mpr fun i hi => (mem _ _).mp hz i (mem_insert_of_mem hi)
  have he := Submodule.eq_of_le_of_finrank_le hle (hmin (insert j s))
  have hz : x ∈ N (insert j s) := he.symm ▸ (mem _ _).mpr hx
  exact (mem _ _).mp hz j (mem_insert_self _ _)

/-- Stack a finite collection of scalar readings. -/
def testRows (O : J → ℕ → E →L[ℝ] ℝ) (s : Finset J) (l : ℕ) : E →L[ℝ] ↥s → ℝ :=
  ContinuousLinearMap.pi fun j : s => O j.val l

private theorem selectRows {O : J → ℕ → E →L[ℝ] ℝ}
    (hO : ∀ j, Summable fun l => ‖O j l‖)
    {V : ℕ → (I → ℝ) →L[ℝ] E} {K : ℝ} (hV : ∀ l, ‖V l‖ ≤ K) :
    ∃ s : Finset J, ∀ x, (∑' l, testRows O s l (V l x)) = 0 →
      ∀ j, (∑' l, O j l (V l x)) = 0 := by
  have hs (j : J) (x : I → ℝ) : Summable fun l => O j l (V l x) := by
    refine Summable.of_norm_bounded ((hO j).mul_right (K*‖x‖)) fun l => ?_
    refine ((O j l).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((V l).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hV l) (norm_nonneg _))
  let L (j : J) : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑' l, O j l (V l x)
      map_add' := fun x y => by simp only [map_add,(hs j x).tsum_add (hs j y)]
      map_smul' := fun c x => by simp only [map_smul,tsum_const_smul'',RingHom.id_apply] }
  obtain ⟨s,hs'⟩ := finite_readings L
  refine ⟨s,fun x hx => hs' x fun j hj => ?_⟩
  have hsum : Summable fun l => testRows O s l (V l x) := Pi.summable.mpr fun i => hs i.val x
  have h := congrFun hx ⟨j,hj⟩
  rw [Pi.tsum_apply hsum] at h
  exact h

variable [CompleteSpace H]

theorem Columns.visible {T : H →L[ℝ] H} {u : I → H →L[ℝ] ℝ} {a : I → ℝ} {t c C γ : ℝ}
    {f : E →L[ℝ] H} {R : H →L[ℝ] E} {X : ℕ → E →L[ℝ] H} {M : ℕ → E →L[ℝ] E}
    {O : J → ℕ → E →L[ℝ] ℝ} (h : Columns T u a t) (hγ₀ : 0 ≤ γ) (hγ : t*exp γ < 1)
    (ha : ∀ i, 1 ≤ a i) (hc : γ < c) (hX : ∀ l, ‖X l‖ ≤ C*exp (-(c*l)))
    (hM : ∀ l, M l = R.comp (X l)) (hzero : X 0 = T.comp f)
    (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l)))
    (hO : ∀ j, Summable fun l => ‖O j l‖)
    (hsep : ∀ w : ℕ → E, (∃ B : ℝ, ∀ l, ‖w l‖ ≤ B) →
      (∀ j, (∑' l, O j l (w l)) = 0) → ∀ i, u i (∑' l, X l (w l)) = 0) :
    ∃ s : Finset J, Visible M (testRows O s) γ := by
  obtain ⟨D,K,hK,hD,hend⟩ := h.decode hγ₀ hγ ha
  let V (l : ℕ) := R.comp (D (l+1))
  have hV (l : ℕ) : ‖V l‖ ≤ ‖R‖*K :=
    (R.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))
  obtain ⟨s,hs⟩ := selectRows hO hV
  refine ⟨s,fun v hv hfix hread => ?_⟩
  obtain ⟨y,B,hy⟩ := state hγ₀ hc hX hM hzero hstep (P := fun n => n ≤ 0)
    (fun _ _ => le_trans) hv hfix
  have hy' (n) (hn : n < 0) := (hy n hn.le).1
  have hB (n) (hn : n ≤ 0) := (hy n hn).2.1
  let x := fun i => u i (y 0)
  have he (l : ℕ) : V l x = v (0-1-l) := by
    unfold V x
    rw [ContinuousLinearMap.comp_apply,hend y B hy' hB,
      show -((l+1:ℕ):ℤ) = 0-1-l by omega,(hy _ (by omega)).2.2.1]
  have htest : (∑' l, testRows O s l (V l x)) = 0 := by
    simp_rw [he]
    exact hread 0 le_rfl
  have hbound : ∃ A : ℝ, ∀ l, ‖V l x‖ ≤ A :=
    ⟨‖R‖*K*‖x‖,fun l => ((V l).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hV l) (norm_nonneg _))⟩
  have hu := hsep _ hbound (hs x htest)
  have hz : y 0 = 0 := by
    refine h.past hγ hy' hB fun i => ?_
    rw [(hy 0 le_rfl).2.2.2.2]
    simpa only [he] using hu i
  rw [← (hy 0 le_rfl).2.2.1,hz,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
