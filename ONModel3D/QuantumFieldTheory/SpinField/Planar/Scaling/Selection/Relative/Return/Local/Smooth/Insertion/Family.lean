module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Low

/-! The normalized centered insertion is a family of energy three. Its remainder
beyond the neutral label is smaller by a fixed power of its depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Packet.Field.Low (Outer)

variable {T : ℝ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

local notation "β" => ((width m:ℝ)^(3:ℝ))

private theorem insertion_above {γ : ℝ} (V : Spectrum s T) {x : Fin r → Test}
    (h : ∀ l, V.Above a M γ (x l)) (n : ℕ) (j : Fin r) :
    V.Above a M γ (normalizedInsertion w x n j) := by
  intro e he' i
  refine (insertion_apply a M w x n j ((V.dual e).row i)).trans (sum_eq_zero fun l _ => ?_)
  exact mul_eq_zero_of_right _ (h l e he' i)

theorem insertionInput_above (V : Spectrum s T) (n : ℕ) (j : Fin r) :
    V.Above a M 3 (insertionInput w n j) :=
  insertion_above a M w V (centered_above a M w V) n j

theorem remainder_above {γ : ℝ} (V : Spectrum s T) (h : ∀ j, V.Above a M γ (insertionTail p w j))
    (n : ℕ) (j : Fin r) : V.Above a M γ (remainderInput p w n j) :=
  insertion_above a M w V h n j

private theorem scale_size : ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (l j : Fin r),
    ∑ e ∈ Jet.box (Fin r) M, |coeff e (insertionScale w n l j)| ≤ C*(n+1:ℝ)^N*β^n := by
  obtain ⟨N,C,hC,h⟩ := power_size (insertion_correction_zero w) M
  have hβ : 0 ≤ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨N,C,hC,fun n l j => ?_⟩
  have he (e) : |coeff e (insertionScale w n l j)| =
      β^n*|coeff e ((insertionCorrection w ^ n) l j)| := by
    rw [insertionScale,coeff_C_mul,abs_mul,abs_of_nonneg (pow_nonneg hβ n)]
  simp only [he,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (h n l j) (pow_nonneg hβ n)).trans_eq (mul_comm _ _)

private theorem combine (k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (j : Fin r) (y : Fin r → Test),
      amount v M k q (normalizedInsertion w y n j) ≤
        C*(n+1:ℝ)^N*β^n*∑ l, amount v M k q (y l) := by
  obtain ⟨N,C,hC,h⟩ := scale_size M w
  refine ⟨N,(Jet.box (Fin r) M).card*C,by positivity,fun n j y => ?_⟩
  rw [normalizedInsertion,mul_sum]
  refine (amount_total M hq _ _).trans (sum_le_sum fun l _ => (amount_scalar M hq _ _).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (amount_nonneg ..)
  exact (mul_le_mul_of_nonneg_left (h n l j) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem remainder_amount (k : ℕ) {q : ℕ} (hq : 2 ≤ q) : ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (j : Fin r),
    amount v M k q (remainderInput p w n j) ≤ C*(n+1:ℝ)^N*β^n := by
  obtain ⟨N,C,hC,h⟩ := combine M w k hq
  refine ⟨N,C*∑ l, amount v M k q (insertionTail p w l),
    mul_nonneg hC (sum_nonneg fun _ _ => amount_nonneg ..),fun n j => (h n j _).trans_eq (by ring)⟩

private theorem polynomial_split (n j N : ℕ) (hj : j ≤ n) :
    (n+1:ℝ)^N ≤ ((n-j:ℕ)+1:ℝ)^N*(j+1:ℝ)^N := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h : (n:ℝ) = (n-j:ℕ)+j := by rw [← Nat.cast_add,Nat.sub_add_cancel hj]
  have h₁ : (0:ℝ) ≤ (n-j:ℕ) := Nat.cast_nonneg _
  have h₂ : (0:ℝ) ≤ j := Nat.cast_nonneg _
  rw [h]
  nlinarith

private theorem walk_insertion (x : Fin r → Test) (u : Site) (t n : ℕ) (j : Fin r) :
    Product.representative a M (Band.Path.walk s u t (normalizedInsertion w x n j)) =
      Product.representative a M (normalizedInsertion w
        (fun l => Product.representative a M (Band.Path.walk s u t (x l))) n j) := by
  apply Product.representative_congr
  intro J
  have hw : Band.Path.walk s u t (normalizedInsertion w x n j) =
      normalizedInsertion w (fun l => Band.Path.walk s u t (x l)) n j := by
    simp only [Band.Path.walk,normalizedInsertion,map_sum,map_smul]
  rw [hw]
  simp only [normalizedInsertion,map_sum,evaluate_smul,map_mul]
  exact sum_congr rfl fun l _ => congrArg (_*·) (Product.representative_agrees a M _ J).symm

private theorem remainder_growth (h : Available s) (D k : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C ≥ (0:ℝ), ∀ (j : Fin r) (u : Site) (n t : ℕ), t ≤ n → Band.Path.Ready m D u t →
      amount v M k q (Product.representative a M
        (Band.Path.walk s u t (remainderInput p w n j))) ≤ C*(b^4)^(n-t) := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨γ,h₃,h₄,ha⟩ := tail_above a M p w h
  obtain ⟨V⟩ := h.2 4 (by norm_num)
  obtain ⟨l₁,j₁,hj₁,C₁,hC₁,h₁⟩ := rep_amount a M V h.1 k hq
  obtain ⟨N₂,C₂,hC₂,h₂⟩ := combine M w l₁ hj₁
  obtain ⟨N₃,l₃,j₃,hj₃,C₃,hC₃,hpath⟩ := Product.pathInput_bound V a M h.1 h₄ D l₁ hj₁
  let θ := b^(3-γ)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hb₀ _
  have hθ₁ : θ*1 < 1 := by
    rw [mul_one]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  obtain ⟨E₁,hE₁,he₁,_⟩ := forced_sum (inv_nonneg.mpr hb₀.le) zero_lt_one
    (by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hb) N₂
  obtain ⟨E₂,hE₂,he₂,_⟩ := forced_sum hθ.le zero_lt_one hθ₁ (N₂+N₃)
  let Z := ∑ l, amount v M l₃ j₃ (insertionTail p w l)
  have hZ : 0 ≤ Z := sum_nonneg fun _ _ => amount_nonneg ..
  refine ⟨C₁*(C₂*(C₃*Z))*(E₁*E₂),by positivity,fun j u n t ht hr => ?_⟩
  have hsum : ∑ l, amount v M l₁ j₁ (Product.representative a M
      (Band.Path.walk s u t (insertionTail p w l))) ≤ pathRate m γ N₃ t*(C₃*Z) := by
    rw [show C₃*Z = ∑ l, C₃*amount v M l₃ j₃ (insertionTail p w l) from mul_sum ..,mul_sum]
    exact sum_le_sum fun l _ => (le_add_of_nonneg_left (amount_nonneg ..)).trans
      (hpath u t _ hr (ha V l))
  have hr₁ : β^n*(n+1:ℝ)^N₂*pathRate m γ N₃ t ≤ E₁*E₂*(b^4)^(n-t) := by
    have hβ : β = b^3 := Real.rpow_ofNat b 3
    have hn : β^n = (b^3)^(n-t)*β^t := by rw [hβ,← pow_add,Nat.sub_add_cancel ht]
    have hθ' : β*b^(-γ) = θ := by rw [← Real.rpow_add hb₀]; rfl
    have hx := he₁ (n-t)
    have hy := he₂ t
    rw [mul_one] at hx hy
    have hx' : ((n-t:ℕ)+1:ℝ)^N₂*(b^3)^(n-t) ≤ E₁*(b^4)^(n-t) := by
      calc
        _ = ((n-t:ℕ)+1:ℝ)^N₂*b⁻¹^(n-t)*(b^4)^(n-t) := by
          rw [mul_assoc,← mul_pow]
          congr 2
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
    calc
      _ ≤ β^n*(((n-t:ℕ)+1:ℝ)^N₂*(t+1:ℝ)^N₂)*pathRate m γ N₃ t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (polynomial_split n t N₂ ht)
          (by positivity)) (pathRate_nonneg ..)
      _ = (((n-t:ℕ)+1:ℝ)^N₂*(b^3)^(n-t))*((t+1:ℝ)^(N₂+N₃)*θ^t) := by
        rw [hn,← hθ',mul_pow β,pathRate,pow_add]
        ring
      _ ≤ (E₁*(b^4)^(n-t))*E₂ := mul_le_mul hx' hy (by positivity) (by positivity)
      _ = _ := by ring
  rw [remainderInput,walk_insertion]
  refine (h₁ _).trans ((mul_le_mul_of_nonneg_left ((h₂ n j _).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))) hC₁).trans ?_)
  calc
    _ = C₁*(C₂*(C₃*Z))*(β^n*(n+1:ℝ)^N₂*pathRate m γ N₃ t) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hr₁ (by positivity)).trans_eq (by ring)

/-- The centered neutral insertion as a family of tests. -/
def insertion (h : Available s) (j : Fin r) : Family a M where
  input n := insertionInput w n j
  growth := 4
  energy := 3
  grows D k q hq := by
    obtain ⟨V⟩ := h.2 3 le_rfl
    have hi := V.inside.low le_rfl
    obtain ⟨C₁,hC₁,h₁⟩ := walk_growth a M h (neutral p w j) D k hq
    obtain ⟨C₂,hC₂,h₂⟩ := remainder_growth a M p w h D k hq
    have hg : (neutral p w j).growth = 4 := by
      rw [Label.growth]
      change ⌈|(3:ℝ)|⌉₊+1 = 4
      norm_num
    rw [hg] at h₁
    refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,fun u n t ht hr => ?_⟩
    have hs : Product.representative a M (Band.Path.walk s u t (insertionInput w n j)) =
        Product.representative a M (Band.Path.walk s u t ((neutral p w j).input n)) +
        Product.representative a M (Band.Path.walk s u t (remainderInput p w n j)) := by
      have hx := Product.representative_congr a M (((insertion_split a M p w hi n j).map
        (linear (S (Digit.Hole.residue m t u)))).map ((posterior s)^t))
      have hy := Product.representative_sub a M
        (Band.Path.walk s u t ((neutral p w j).input n+remainderInput p w n j))
        (Band.Path.walk s u t (remainderInput p w n j))
      rw [← walk_sub,add_sub_cancel_right] at hy
      rw [hy,sub_add_cancel]
      exact hx
    rw [hs,add_mul]
    exact (Product.amount_add v M k hq _ _).trans (add_le_add (h₁ u n t ht hr) (h₂ j u n t ht hr))
  above V n := insertionInput_above a M w V n j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
