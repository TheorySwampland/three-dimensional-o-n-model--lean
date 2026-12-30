module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of the hidden function when its low part is removed at every
level. A removal subtracts finitely many bounded functions, and the rest
has a small prediction at a larger wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {E : Type*} [NormedAddCommGroup E]

/-- The low functions, read at radius `u` and removed up to radius `v`. The
class `S` contains the symmetric and centered functions in question. -/
structure Removal (S : Set (Ω → ℝ)) (u v : ℕ) (C η : ℝ) (low : E → Ω → ℝ) (coef : (Ω → ℝ) → E) :
    Prop where
  measurable : ∀ x, Measurable (low x)
  size : ∀ x σ, |low x σ| ≤ C*‖x‖
  support : ∀ x, DependsOn (low x) (box v : Set Site)
  coef_le : ∀ X ∈ S, IsBoundedObservable X → DependsOn X (box u : Set Site) →
    ‖coef X‖ ≤ C*prediction X u
  rest : ∀ X ∈ S, IsBoundedObservable X → DependsOn X (box u : Set Site) →
    prediction (fun σ => X σ-low (coef X) σ) v ≤ η*prediction X u

variable {S : Set (Ω → ℝ)} {u v : ℕ} {C η : ℝ} {low : E → Ω → ℝ} {coef : (Ω → ℝ) → E}

theorem Removal.bounded (h : Removal S u v C η low coef) (x : E) : IsBoundedObservable (low x) :=
  ⟨h.measurable x,_,h.size x⟩

/-- Grid steps, wall radii and the larger radii at which the rest is read. -/
structure Steps (m q : ℕ) (t u v : ℕ → ℕ) : Prop where
  scale : ∀ l, t (l+1) = width m*t l
  positive : ∀ l, 1 ≤ u l
  larger : ∀ l, u l ≤ v l
  spaced : ∀ l, 16*u l < t l*q
  inside : ∀ l, t l*m+v l ≤ u (l+1)

/-- The next hidden function after the removal of the low part. -/
def descend (m t u' : ℕ) (low : E → Ω → ℝ) (x : E) (X : Ω → ℝ) : Ω → ℝ :=
  fromWall u' (gather t m fun σ => X σ-low x σ)

theorem prediction_le_size {X : Ω → ℝ} (hX : IsBoundedObservable X) (hu : 1 ≤ u) :
    prediction X u ≤ size 1 u X := by
  rw [size_one hX]
  exact prediction_le_integral hu hX.1 (hX.integrable _)

/-- The removed coefficients and every moment of the hidden function decay
geometrically, with constants free of the number of levels. -/
theorem hidden_decay {H : ℝ} (hH : 0 < H) (hp : Pin H) {q : ℕ} (hq : 0 < q) (m p : ℕ) {C : ℝ}
    (hC : 0 < C) : ∃ D > (0:ℝ), ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ {S : Set (Ω → ℝ)} {t u v : ℕ → ℕ} {η : ℝ}
      {low : ℕ → E → Ω → ℝ} {coef : ℕ → (Ω → ℝ) → E} {n : ℕ} {G : ℕ → Ω → ℝ} {M : ℝ},
      Steps m q t u v → (∀ l < n, Removal S (u l) (v l) C η (low l) (coef l)) →
      2*((width m:ℝ)^3*H*η) ≤ 1 → (∀ l ≤ n, G l ∈ S) → IsBoundedObservable (G 0) →
      DependsOn (G 0) (box (u 0) : Set Site) → 0 < M → (∀ σ, |G 0 σ| ≤ M) →
      (∀ l < n, G (l+1) = descend m (t l) (u (l+1)) (low l) (coef l (G l)) (G l)) →
      ∀ l ≤ n, IsBoundedObservable (G l) ∧ DependsOn (G l) (box (u l) : Set Site) ∧
        size 1 (u l) (G l) ≤ M*(1/2)^l ∧ (l < n → ‖coef l (G l)‖ ≤ C*M*(1/2)^l) ∧
        size (p+1) (u l) (G l) ≤ D*M*ρ^l := by
  obtain ⟨w,_,D,hD,ρ,hρ,hdecay⟩ := Ladder.decay hH hp hq m p (ϑ := 1/2) (by norm_num) (by norm_num)
  let N : ℝ := (box m).card
  have hN : N = (width m:ℝ)^3 := by
    unfold N
    rw [box_card,Nat.cast_pow]
    rfl
  let B := N*(C*C)+1
  have hB : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨D*B,by positivity,ρ,hρ,?_⟩
  intro S t u v η low coef n G M hs hR hη hS hb₀ hd₀ hM hM₀ hnext
  have hu (l : ℕ) : 1 ≤ u l := hs.positive l
  have hv (l : ℕ) : 1 ≤ v l := (hu l).trans (hs.larger l)
  have hbase (l : ℕ) (hl : l ≤ n) : IsBoundedObservable (G l) ∧
      DependsOn (G l) (box (u l) : Set Site) ∧ size 1 (u l) (G l) ≤ M*(1/2)^l := by
    induction l with
    | zero =>
      refine ⟨hb₀,hd₀,?_⟩
      rw [pow_zero,mul_one]
      exact size_bound hM₀ hb₀.1 0 _
    | succ l ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
      have hr := hR l (by omega)
      let Y := fun σ => G l σ-low l (coef l (G l)) σ
      have hY : IsBoundedObservable Y := h₁.sub (hr.bounded _)
      have hYs : DependsOn Y (box (v l) : Set Site) := fun σ τ e =>
        congrArg₂ (· - ·) (h₂.mono (Finset.coe_subset.mpr (Cut.box_subset (hs.larger l))) e)
          (hr.support _ e)
      have hg := gather_bounded (t l) m hY
      rw [hnext l (by omega)]
      refine ⟨hg.gibbsAverage _,wall_support hg.1 (gather_support hYs (hs.inside l)) (hu _)
        le_rfl,?_⟩
      have h₄ := mean_next hH hp (hv l) hY hYs (hs.inside l)
      have h₅ := hr.rest _ (hS l (by omega)) h₁ h₂
      have h₆ := prediction_le_size h₁ (hu l)
      have h₇ := size_nonneg 1 (u l) (G l)
      have hη' : (width m:ℝ)^3*H*η ≤ 1/2 := by linarith only [hη]
      have h₈ := Stress.Fixed.prediction_nonneg (G l) (u l)
      calc
        _ ≤ N*(H*prediction Y (v l)) := h₄
        _ ≤ N*(H*(η*prediction (G l) (u l))) := by gcongr
        _ = (width m:ℝ)^3*H*η*prediction (G l) (u l) := by rw [hN]; ring
        _ ≤ 1/2*size 1 (u l) (G l) := mul_le_mul hη' h₆ h₈ (by norm_num)
        _ ≤ 1/2*(M*(1/2)^l) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hcoef (l : ℕ) (hl : l < n) : ‖coef l (G l)‖ ≤ C*M*(1/2)^l := by
    obtain ⟨h₁,h₂,h₃⟩ := hbase l hl.le
    refine ((hR l hl).coef_le _ (hS l hl.le) h₁ h₂).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((prediction_le_size h₁ (hu l)).trans h₃) hC.le
  let g (l : ℕ) (σ : Ω) : ℝ := if l ≤ n then |G l σ| else 0
  let e (l : ℕ) (σ : Ω) : ℝ := if l ≤ n then N*(C*(C*M)) else 0
  have hzero : IsBoundedObservable fun _ : Ω => (0:ℝ) := .of_continuous continuous_const
  have hconst : IsBoundedObservable fun _ : Ω => N*(C*(C*M)) := .of_continuous continuous_const
  have habs {X : Ω → ℝ} (hX : IsBoundedObservable X) : IsBoundedObservable fun σ => |X σ| := by
    obtain ⟨B,hB⟩ := hX.2
    exact ⟨hX.1.abs,B,fun σ => by rw [abs_abs]; exact hB σ⟩
  have hg (l : ℕ) (hl : l ≤ n) : g l = fun σ => |G l σ| := funext fun σ => ite_eq_left hl
  have hg' (l : ℕ) (hl : ¬l ≤ n) : g l = fun _ => 0 := funext fun σ => ite_eq_right hl
  have he (l : ℕ) (hl : l ≤ n) : e l = fun _ => N*(C*(C*M)) := funext fun σ => ite_eq_left hl
  have he' (l : ℕ) (hl : ¬l ≤ n) : e l = fun _ => 0 := funext fun σ => ite_eq_right hl
  have hladder : Ladder m q t u u g e := by
    refine ⟨hs.scale,hu,fun _ => le_rfl,hs.spaced,fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_,
      fun l => ?_,fun l => ?_,fun l σ => ?_,fun l σ => ?_,fun l σ => ?_⟩
    · exact (Nat.add_le_add_left (hs.larger l) _).trans (hs.inside l)
    · exact (Nat.add_le_add_left (hs.larger l) _).trans (hs.inside l)
    · by_cases hl : l ≤ n
      · rw [hg l hl]; exact habs (hbase l hl).1
      · rw [hg' l hl]; exact hzero
    · by_cases hl : l ≤ n
      · rw [he l hl]; exact hconst
      · rw [he' l hl]; exact hzero
    · by_cases hl : l ≤ n
      · rw [hg l hl]; exact fun σ τ h => congrArg abs ((hbase l hl).2.1 h)
      · rw [hg' l hl]; exact fun _ _ _ => rfl
    · by_cases hl : l ≤ n
      · rw [he l hl]; exact fun _ _ _ => rfl
      · rw [he' l hl]; exact fun _ _ _ => rfl
    · unfold g; split_ifs <;> positivity
    · unfold e; split_ifs <;> positivity
    · by_cases hl : l+1 ≤ n
      · rw [hg _ hl,he _ hl,hg l (by omega)]
        have hr := hR l (by omega)
        have h₁ := (hbase l (by omega)).1
        have hY := h₁.sub (hr.bounded (coef l (G l)))
        have hc := (hcoef l (by omega)).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
        have hlow (τ : Ω) : |low l (coef l (G l)) τ| ≤ C*(C*M) :=
          (hr.size _ τ).trans (mul_le_mul_of_nonneg_left hc hC.le)
        rw [hnext l (by omega)]
        have h₂ : |descend m (t l) (u (l+1)) (low l) (coef l (G l)) (G l) σ| ≤
            fromWall (u (l+1)) (fun τ => gather (t l) m (fun τ => |G l τ|) τ+N*(C*(C*M))) σ := by
          refine (abs_integral_le_integral_abs).trans ?_
          refine wall_mono (habs (gather_bounded _ m hY)) ((gather_bounded _ m (habs h₁)).add
            hconst) (fun τ => ?_) _ σ
          refine (gather_abs _ _ _ _).trans ?_
          calc
            _ ≤ ∑ e ∈ box m, (|G l (θ (t l • e) τ)|+C*(C*M)) :=
              sum_le_sum fun e _ => (abs_sub _ _).trans (add_le_add le_rfl (hlow _))
            _ = _ := by
              rw [sum_add_distrib,sum_const,nsmul_eq_mul]
              rfl
        rw [wall_add (gather_bounded _ m (habs h₁)) hconst] at h₂
        refine h₂.trans_eq (congrArg (_ + ·) ?_)
        change ∫ _, N*(C*(C*M)) ∂_ = _
        rw [integral_const,probReal_univ,one_smul]
      · rw [hg' _ hl]
        exact add_nonneg (integral_nonneg fun τ => sum_nonneg fun _ _ => by
          unfold g; split_ifs <;> positivity) (by unfold e; split_ifs; positivity)
  have hBM : M ≤ B*M := le_mul_of_one_le_left hM.le hB
  have hall := hdecay hladder (B*M) (by positivity) (fun l => ?_) ?_ (fun l => ?_)
  · intro l hl
    obtain ⟨h₁,h₂,h₃⟩ := hbase l hl
    refine ⟨h₁,h₂,h₃,hcoef l,?_⟩
    have h₄ := hall l
    rw [hg l hl] at h₄
    refine (size_mono (habs h₁) (fun σ => le_rfl) h₁.1 _ _).trans (h₄.trans_eq ?_)
    ring
  · by_cases hl : l ≤ n
    · obtain ⟨h₁,_,h₃⟩ := hbase l hl
      rw [hg l hl,size_one (habs h₁)]
      simp only [abs_abs]
      rw [← size_one h₁]
      exact h₃.trans (mul_le_mul_of_nonneg_right hBM (by positivity))
    · rw [hg' l hl,size_one hzero]
      simp only [abs_zero,integral_zero]
      positivity
  · rw [hg 0 (Nat.zero_le _)]
    exact (size_bound (fun σ => by rw [abs_abs]; exact hM₀ σ) (habs hb₀).1 _ _).trans hBM
  · have h₁ : N*(C*(C*M)) ≤ B*M := by
      unfold B
      linarith only [hM]
    refine (size_bound (B := N*(C*(C*M))) (fun σ => ?_) ?_ _ _).trans h₁
    · unfold e
      split_ifs
      · exact (abs_of_nonneg (by positivity)).le
      · rw [abs_zero]; positivity
    · by_cases hl : l+1 ≤ n
      · rw [he _ hl]; exact measurable_const
      · rw [he' _ hl]; exact measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
