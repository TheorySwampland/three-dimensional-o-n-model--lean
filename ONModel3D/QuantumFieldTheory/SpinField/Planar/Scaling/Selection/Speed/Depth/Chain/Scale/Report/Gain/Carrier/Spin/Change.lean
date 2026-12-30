module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Private
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Decay of the private change in every moment. Its mean contracts at
every level, and the new terms come from the hidden function, whose
sizes are known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Stress.Fixed.Construction
open Meet
open Recovery.Layer.Band.Tree (combine width_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- Letter cells of the levels, with the grids of the hidden function. -/
structure Cells (m : ℕ) (ℓ t u : ℕ → ℕ) : Prop where
  next : ∀ l, ℓ (l+1) = combine m (ℓ l)
  grid : ∀ l, t (l+1) = width (ℓ l)
  positive : ∀ l, 1 ≤ ℓ l
  wall : ∀ l, u l ≤ ℓ l

/-- The radius of the free cube for private changes. -/
def reach (ℓ : ℕ) : ℕ := 5*width ℓ

private theorem reach_next {m : ℕ} (ℓ : ℕ) : width ℓ*m+reach ℓ ≤ reach (combine m ℓ) := by
  unfold reach
  rw [width_combine]
  have : width m = 2*m+1 := rfl
  rw [this]
  nlinarith [Nat.zero_le (width ℓ*m)]

theorem private_decay {H : ℝ} (hH : 0 < H) (hp : Pin H) {q : ℕ} (hq : 0 < q) (m p : ℕ) :
    ∃ w ≥ p, ∃ ρ ∈ Set.Ioo (0:ℝ) 1, ∀ E > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {A : Type} [Fintype A] {K : Channel (width m) A} {U : ℕ → Sensor Ω A} {c : Law A}
      {ℓ t u v : ℕ → ℕ} {n : ℕ} {Y : ℕ → Ω → ℝ} {V : ℕ → Ω → A → ℝ} {M : ℝ},
      Mixing.Interior K → Steps m q t u v → Cells m ℓ t u → 0 < M →
      (∀ l, IsBoundedObservable (Y l)) → (∀ l, DependsOn (Y l) (box (v l) : Set Site)) →
      (∀ l ≤ n, ∀ a, IsBoundedObservable fun σ => V l σ a) →
      (∀ l ≤ n, ∀ a, DependsOn (fun σ => V l σ a) (box (ℓ l) : Set Site)) →
      (∀ l < n, ∀ a, IsBoundedObservable fun σ =>
        outward (U l) K (fun e => θ (width (ℓ l) • e)) (V l) σ a) →
      (∀ l < n, V (l+1) = nextChange (U l) (U (l+1)) K c (ℓ l) (ℓ (l+1)) (u (l+1)) (t l)
        (Y l) (V l)) →
      (∀ l < n, size 1 (reach (ℓ (l+1))) (total fun σ a => fromWall (ℓ (l+1))
        (fun τ => outward (U l) K (fun e => θ (width (ℓ l) • e)) (V l) τ a) σ) ≤
          1/2*size 1 (reach (ℓ l)) (total (V l))) →
      (∀ l < n, size 1 (u (l+1)) (gather (t l) m (Y l)) ≤ E*M*(1/2)^l) →
      (∀ l < n, size (w+1) (u (l+1)) (gather (t l) m (Y l)) ≤ E*M) →
      size (w+1) (reach (ℓ 0)) (total (V 0)) ≤ M →
      ∀ l ≤ n, size (p+1) (reach (ℓ l)) (total (V l)) ≤ D*M*ρ^l := by
  obtain ⟨w,hw,D,hD,ρ,hρ,hdecay⟩ := Ladder.decay hH hp (q := 81) (by norm_num) m p (ϑ := 3/4)
    (by norm_num) (by norm_num)
  obtain ⟨C₁,hC₁,hone⟩ := size_gather hH hp 0 q hq
  obtain ⟨C₂,hC₂,hhigh⟩ := size_gather hH hp w q hq
  refine ⟨w,hw,ρ,hρ,fun E hE => ?_⟩
  let N : ℝ := (box m).card
  let F₁ := 2*(C₁*(N^((0+1:ℕ):ℝ)⁻¹+N))*(2*E)
  let F₂ := 2*(C₂*(N^((w+1:ℕ):ℝ)⁻¹+N))*(2*E)
  let B := 1+4*F₁+F₂
  have hF₁ : 0 ≤ F₁ := by positivity
  have hF₂ : 0 ≤ F₂ := by positivity
  have hB : 1 ≤ B := by unfold B; linarith only [hF₁,hF₂]
  refine ⟨D*B,by positivity,?_⟩
  intro A _ K U c ℓ t u v n Y V M hc hs hl hM hY hYs hV hVs hO hnext hshrink hmean hbig hfirst
  let r (l : ℕ) := reach (ℓ l)
  let Z (l : ℕ) (σ : Ω) := gather (t l) m (Y l) σ-fromWall (u (l+1)) (gather (t l) m (Y l)) σ
  let f (l : ℕ) (σ : Ω) := 2*gather (width (ℓ l)) m (fun τ => |Z l τ|) σ
  have hG (l : ℕ) := gather_bounded (t l) m (hY l)
  have hu (l : ℕ) : 1 ≤ u l := hs.positive l
  have hZ (l : ℕ) : IsBoundedObservable (Z l) := (hG l).sub ((hG l).gibbsAverage _)
  have hZs (l : ℕ) : DependsOn (Z l) (box (u (l+1)) : Set Site) := by
    have h₁ := gather_support (hYs l) (hs.inside l)
    exact fun σ τ e => congrArg₂ (· - ·) (h₁ e) (wall_support (hG l).1 h₁ (hu _) le_rfl e)
  have hf (l : ℕ) : IsBoundedObservable (f l) := (gather_bounded _ m (abs_bounded (hZ l))).smul 2
  have hroom (l : ℕ) : width (ℓ l)*m+u (l+1) ≤ r (l+1) := by
    have h₁ := hl.wall (l+1)
    unfold r reach
    rw [hl.next l] at h₁ ⊢
    unfold combine at h₁ ⊢
    unfold width at h₁ ⊢
    nlinarith [Nat.zero_le (ℓ l*m)]
  have hfs (l : ℕ) : DependsOn (f l) (box (r (l+1)) : Set Site) := by
    have h₁ := gather_support (X := fun τ => |Z l τ|) (fun σ τ e => congrArg abs (hZs l e))
      (hroom l)
    exact fun σ τ e => congrArg (2*·) (h₁ e)
  have hZsize (k l : ℕ) : size (k+1) (u (l+1)) (fun τ => |Z l τ|) ≤
      2*size (k+1) (u (l+1)) (gather (t l) m (Y l)) := by
    have h₁ : size (k+1) (u (l+1)) (fun τ => |Z l τ|) ≤ size (k+1) (u (l+1))
        (fun σ => |gather (t l) m (Y l) σ|+|fromWall (u (l+1)) (gather (t l) m (Y l)) σ|) :=
      size_mono ((abs_bounded (hG l)).add (abs_bounded ((hG l).gibbsAverage _)))
        (fun σ => by rw [abs_abs]; exact abs_sub _ _) (hZ l).1.abs _ _
    have h₂ {X : Ω → ℝ} (hX : IsBoundedObservable X) (r' : ℕ) :
        size (k+1) r' (fun σ => |X σ|) ≤ size (k+1) r' X := by
      refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) (size_nonneg _ _ _)
        (show k+1 ≠ 0 by omega)).mp ?_
      rw [size_pow (abs_bounded hX),size_pow hX]
      simp only [abs_abs,le_refl]
    have h₃ := size_wall (hu (l+1)) le_rfl (hG l) k
    refine h₁.trans ((size_add (abs_bounded (hG l)) (by omega) _).trans ?_)
    have h₄ := h₂ (hG l) (u (l+1))
    have h₅ := h₂ ((hG l).gibbsAverage (box (u (l+1)-1))) (u (l+1))
    change _+size (k+1) (u (l+1)) (fun σ => |fromWall (u (l+1)) (gather (t l) m (Y l)) σ|) ≤ _
    refine (add_le_add h₄ (h₅.trans h₃)).trans_eq (two_mul _).symm
  have hfsize {k : ℕ} {C a : ℝ} (hC : 0 < C) (l : ℕ)
      (h : ∀ {r R t n : ℕ} {F : Ω → ℝ}, 1 ≤ r → 16*r < t*q → IsBoundedObservable F →
        DependsOn F (box r : Set Site) →
        (∀ e ∈ box n, StatisticalMechanics.move (t • e) (box (4*r)) ⊆ box (4*R)) →
        size (k+1) R (gather t n F) ≤ C*(((box n).card:ℝ)^((k+1:ℕ):ℝ)⁻¹*size (k+1) r F+
          (box n).card*size 1 r F))
      (ha : size (k+1) (u (l+1)) (gather (t l) m (Y l)) ≤ a) :
      size (k+1) (r (l+1)) (f l) ≤ 2*(C*(N^((k+1:ℕ):ℝ)⁻¹+N))*(2*a) := by
    have h₀ : 16*u (l+1) < width (ℓ l)*q := by
      have := hs.spaced (l+1)
      rwa [hl.grid] at this
    have h₁ := h (R := r (l+1)) (hu (l+1)) h₀ (abs_bounded (hZ l)) (fun σ τ e => congrArg abs (hZs l e))
      (fun e he => grid_cube (n := m) he (by have := hroom l; omega))
    have h₂ := size_order (abs_bounded (hZ l)) (show 1 ≤ k+1 by omega) (u (l+1))
    have h₃ := (hZsize k l).trans (mul_le_mul_of_nonneg_left ha zero_le_two)
    have h₄ : size (k+1) (r (l+1)) (f l) ≤
        2*size (k+1) (r (l+1)) (gather (width (ℓ l)) m fun τ => |Z l τ|) := by
      have hb := gather_bounded (width (ℓ l)) m (abs_bounded (hZ l))
      refine (pow_le_pow_iff_left₀ (size_nonneg _ _ _) (mul_nonneg zero_le_two (size_nonneg _ _ _))
        (show k+1 ≠ 0 by omega)).mp ?_
      rw [mul_pow,size_pow (hf l),size_pow hb,← integral_const_mul]
      refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
      change |2*_|^(k+1) = _
      rw [abs_mul,abs_two,mul_pow]
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have h₅ : 0 ≤ N^((k+1:ℕ):ℝ)⁻¹ := Real.rpow_nonneg hN _
    calc
      _ ≤ 2*(C*(N^((k+1:ℕ):ℝ)⁻¹*(2*a)+N*(2*a))) := h₄.trans (mul_le_mul_of_nonneg_left
        (h₁.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₃ h₅)
          (mul_le_mul_of_nonneg_left (h₂.trans h₃) hN)) hC.le)) zero_le_two)
      _ = _ := by ring
  have hpoint (l : ℕ) (hln : l < n) (σ : Ω) : total (V (l+1)) σ ≤
      total (fun σ a => fromWall (ℓ (l+1)) (fun τ => outward (U l) K
        (fun e => θ (width (ℓ l) • e)) (V l) τ a) σ) σ+f l σ := by
    rw [hnext l hln]
    refine (total_add _ _ σ).trans (add_le_add le_rfl ?_)
    exact total_change c (width_pos _) _ σ
  have hbase (l : ℕ) (hln : l ≤ n) : size 1 (r l) (total (V l)) ≤ B*M*(3/4)^l := by
    induction l with
    | zero =>
      rw [pow_zero,mul_one]
      exact (size_order (total_bounded (hV 0 hln)) (by omega) _).trans
        (hfirst.trans (le_mul_of_one_le_left hM.le hB))
    | succ l ih =>
      have h₁ := ih (by omega)
      have hW : IsBoundedObservable (total fun σ a => fromWall (ℓ (l+1)) (fun τ => outward (U l) K
          (fun e => θ (width (ℓ l) • e)) (V l) τ a) σ) :=
        total_bounded fun a => (hO l (by omega) a).gibbsAverage _
      have h₂ := size_mono (hW.add (hf l)) (fun σ => by
        rw [abs_of_nonneg (total_nonneg _ σ)]
        exact hpoint l (by omega) σ) (total_bounded (hV (l+1) hln)).1 1 (r (l+1))
      refine h₂.trans ((size_add hW le_rfl _).trans ?_)
      have h₃ := hshrink l (by omega)
      have h₄ : size 1 (r (l+1)) (f l) ≤ F₁*(M*(1/2)^l) := by
        refine (hfsize (k := 0) hC₁ l hone (hmean l (by omega))).trans_eq ?_
        unfold F₁
        ring
      have h₅ : (1/2:ℝ)^l ≤ (3/4)^l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
      have h₆ : F₁*(M*(1/2)^l) ≤ F₁*(M*(3/4)^l) := by gcongr
      have h₇ : 4*F₁*(M*(3/4)^l) ≤ B*(M*(3/4)^l) :=
        mul_le_mul_of_nonneg_right (by unfold B; linarith only [hF₂]) (by positivity)
      calc
        _ ≤ 1/2*(B*M*(3/4)^l)+F₁*(M*(3/4)^l) :=
          add_le_add (h₃.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (h₄.trans h₆)
        _ ≤ 1/2*(B*M*(3/4)^l)+1/4*(B*(M*(3/4)^l)) := by linarith only [h₇]
        _ = _ := by rw [pow_succ]; ring
  let g (l : ℕ) (σ : Ω) : ℝ := if l ≤ n then total (V l) σ else 0
  let e (l : ℕ) (σ : Ω) : ℝ := if 1 ≤ l ∧ l ≤ n then f (l-1) σ else 0
  have hzero : IsBoundedObservable fun _ : Ω => (0:ℝ) := .of_continuous continuous_const
  have hg (l : ℕ) (h : l ≤ n) : g l = total (V l) := funext fun σ => ite_eq_left h
  have hg' (l : ℕ) (h : ¬l ≤ n) : g l = fun _ => 0 := funext fun σ => ite_eq_right h
  have he (l : ℕ) (h : l+1 ≤ n) : e (l+1) = f l := funext fun σ => ite_eq_left ⟨by omega,h⟩
  have he' (l : ℕ) (h : ¬(1 ≤ l ∧ l ≤ n)) : e l = fun _ => 0 := funext fun σ => ite_eq_right h
  have hecase (l : ℕ) {P : (Ω → ℝ) → Prop} (h₀ : P fun _ => 0) (h₁ : ∀ k, l = k+1 → P (f k)) :
      P (e l) := by
    by_cases h : 1 ≤ l ∧ l ≤ n
    · obtain ⟨k,rfl⟩ : ∃ k, l = k+1 := ⟨l-1,by omega⟩
      rw [he k h.2]
      exact h₁ k rfl
    · rw [he' l h]
      exact h₀
  have hfpos (l : ℕ) (σ : Ω) : 0 ≤ f l σ :=
    mul_nonneg zero_le_two (sum_nonneg fun _ _ => abs_nonneg _)
  have hladder : Ladder m 81 (fun l => width (ℓ l)) r ℓ g e := by
    refine ⟨fun l => ?_,hl.positive,fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_,
      fun l => ?_,fun l => ?_,fun l => ?_,fun l σ => ?_,fun l σ => ?_,fun l σ => ?_⟩
    · rw [hl.next,width_combine,Nat.mul_comm]
    · unfold r reach width; omega
    · unfold r reach
      have := width_pos (ℓ l)
      omega
    · rw [hl.next]
      unfold combine
      rw [Nat.mul_comm]
    · change width (ℓ l)*m+reach (ℓ l) ≤ reach (ℓ (l+1))
      rw [hl.next]
      exact reach_next _
    · by_cases h : l ≤ n
      · rw [hg l h]; exact total_bounded (hV l h)
      · rw [hg' l h]; exact hzero
    · exact hecase l hzero fun k _ => hf k
    · by_cases h : l ≤ n
      · rw [hg l h]
        refine total_support fun a => (hVs l h a).mono (Finset.coe_subset.mpr (Cut.box_subset ?_))
        unfold r reach width; omega
      · rw [hg' l h]; exact fun _ _ _ => rfl
    · exact hecase l (P := fun X => DependsOn X (box (r l) : Set Site)) (fun _ _ _ => rfl)
        fun k hk => hk ▸ hfs k
    · unfold g; split_ifs <;> [exact total_nonneg _ _; exact le_rfl]
    · exact hecase l (P := fun X => 0 ≤ X σ) le_rfl fun k _ => hfpos k σ
    · by_cases h : l+1 ≤ n
      · rw [hg _ h,he _ h,hg l (by omega)]
        refine (hpoint l (by omega) σ).trans (add_le_add ?_ le_rfl)
        refine (total_wall (hO l (by omega)) _ σ).trans (wall_mono
          (total_bounded (hO l (by omega))) (gather_bounded _ m (total_bounded (hV l (by omega))))
          (fun τ => total_outward hc _ τ) _ σ)
      · rw [hg' _ h]
        exact add_nonneg (integral_nonneg fun τ => sum_nonneg fun _ _ => by
          unfold g; split_ifs <;> [exact total_nonneg _ _; exact le_rfl])
          (hecase _ (P := fun X => 0 ≤ X σ) le_rfl fun k _ => hfpos k σ)
  have hBM : M ≤ B*M := le_mul_of_one_le_left hM.le hB
  have hz (k r' : ℕ) : size (k+1) r' (fun _ : Ω => (0:ℝ)) ≤ 0 :=
    size_bound (fun _ => abs_zero.le) measurable_const _ _
  have hall := hdecay hladder (B*M) (by positivity) (fun l => ?_) ?_ (fun l => ?_)
  · intro l h
    have h₁ := hall l
    rw [hg l h] at h₁
    exact h₁.trans_eq (by ring)
  · by_cases h : l ≤ n
    · rw [hg l h]; exact hbase l h
    · rw [hg' l h]; exact (hz 0 _).trans (by positivity)
  · rw [hg 0 (Nat.zero_le _)]; exact hfirst.trans hBM
  · by_cases h : l+1 ≤ n
    · rw [he l h]
      refine (hfsize (k := w) hC₂ l hhigh (hbig l (by omega))).trans ?_
      calc
        _ = F₂*M := by unfold F₂; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold B; linarith only [hF₁]) hM.le
    · rw [he' _ fun hh => h hh.2]; exact (hz w _).trans (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
