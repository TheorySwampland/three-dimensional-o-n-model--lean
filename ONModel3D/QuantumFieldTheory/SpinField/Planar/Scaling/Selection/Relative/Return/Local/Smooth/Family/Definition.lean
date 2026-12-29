module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Cluster

/-! A family of tests indexed by depth, bounded along every ready path until its
own depth. Normalized labels are examples; the centered neutral insertion is
another one, which is not an exact eigenvector of one digit. -/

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

variable {q : ℕ}

/-- Tests at every depth with one growth exponent for the remaining normalization. -/
structure Family where
  input : ℕ → Test
  growth : ℕ
  energy : ℝ
  grows : ∀ (D k : ℕ) {p : ℕ}, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ (u : Site) (n j : ℕ), j ≤ n →
    Band.Path.Ready m D u j → amount v M k p (Product.representative a M
      (Band.Path.walk s u j (input n))) ≤ C*(b^growth)^(n-j)
  above : ∀ {T : ℝ} (V : Spectrum s T) (n : ℕ), V.Above a M energy (input n)

def Label.family (h : Available s) (P : Label s) : Family a M where
  input := P.input
  growth := P.growth
  energy := P.energy
  grows D k _ hp := walk_growth a M h P D k hp
  above V n := P.frame.normalized_above V a M n _

namespace Family

variable {a M}

def batch (P : Fin q → Family a M) (n : ℕ) (i : Fin q) := (P i).input n

theorem batch_above {T : ℝ} (V : Spectrum s T) (P : Fin q → Family a M)
    (n : ℕ) (i : Fin q) : V.Above a M (P i).energy (batch P n i) := (P i).above V n

theorem path_growth (P : Family a M) (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (n j : ℕ), j ≤ n → Band.Path.Ready m D u j →
      amount v M k p (Product.pathInput a M u j (P.input n)) ≤ C*(b^P.growth)^(n-j) := by
  obtain ⟨C,hC,h'⟩ := P.grows D (k+1) hp
  refine ⟨4*2^k*((m:ℝ)+2)^(k+1)*C,by positivity,fun u n j hj hr => ?_⟩
  refine (Product.shift_amount v M k hp _ _).trans ?_
  have hd : ‖Digit.Hole.digit m j u‖ ≤ (m:ℝ) := mem_box_norm.mp (Digit.Hole.digit_mem m j u)
  rw [mul_assoc (4*2^k*((m:ℝ)+2)^(k+1))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add hd le_rfl) _) (by positivity)) (h' u n j hj hr) (amount_nonneg ..) (by positivity)

theorem input_growth (P : Family a M) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ n, amount v M k p (Product.representative a M (P.input n)) ≤ C*(b^P.growth)^n := by
  obtain ⟨C,hC,h⟩ := P.grows 1 k hp
  refine ⟨C,hC,fun n => ?_⟩
  have hr : Band.Path.Ready m 1 0 0 := fun start z hz hD => by omega
  simpa only [Band.Path.walk_zero,Nat.sub_zero] using h 0 n 0 (Nat.zero_le n) hr

def clusterGrowth (P : Fin q → Family a M) : ℕ := ∑ i, (P i).growth

theorem growth_prod (P : Fin q → Family a M) (t : ℕ) :
    ∏ i, (b^(P i).growth)^t = (b^clusterGrowth P)^t := by
  rw [prod_pow,prod_pow_eq_pow_sum,clusterGrowth]

variable (a M)

theorem rest_growth (h : Available s) (P : Fin q → Family a M) (K : ℝ) (D k : ℕ) {p : ℕ}
    (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ (u : Site) (w : Fin q → Site) (n l t : ℕ), t ≤ l → l ≤ n →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      (∀ i, Band.Path.Ready m D (w i+u) t) →
        amount v M k p (Product.representative a M (clusterRest s (batch P n) w u t)) ≤
          C*(b^clusterGrowth P)^(n-t) := by
  have hb := base_one v
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  let G := b^clusterGrowth P
  have hG : 0 < G := by positivity
  let W : ℝ := clusterGrowth P+1
  let θ := b^(-W)
  have hθ : 0 < θ := Real.rpow_pos_of_pos hb₀ _
  have hθ₁ : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.le (by dsimp only [W]; linarith [Nat.cast_nonneg (α := ℝ) (clusterGrowth P)])
  have hθG : θ*G < 1 := by
    have he : θ*G = b^(-W+(clusterGrowth P:ℝ)) := by rw [Real.rpow_add hb₀,Real.rpow_natCast]
    rw [he]
    exact Real.rpow_lt_one_of_one_lt_of_neg hb (by dsimp only [W]; linarith)
  obtain ⟨V⟩ := h.2 3 le_rfl
  obtain ⟨l₁,j₁,hj₁,C₁,hC₁,h₁⟩ := Product.uniform_power a M V h.1 k hp
  obtain ⟨l₂,j₂,hj₂,C₂,hC₂,h₂⟩ := Product.joint_amount (M := M) s q (K+2) W l₁ hj₁
  choose C₃ hC₃ h₃ using fun i => path_growth (P i) D l₂ hj₂
  obtain ⟨E,hE,_,hsum⟩ := forced_sum hθ.le hG hθG 0
  let C₀ := C₁*(C₂*∏ i, C₃ i)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hC₁ (mul_nonneg hC₂ (prod_nonneg fun i _ => hC₃ i))
  refine ⟨C₀*E,mul_nonneg hC₀ hE,fun u w n l t ht hl hw hd hr => ?_⟩
  let c := Digit.Hole.residue m t u
  have hc : c ∈ box (radius m l) := box_mono ht (Digit.Hole.residue_mem m t u)
  have hr' (i) : Band.Path.Ready m D (w i+c) t := by
    apply ready_of_shift (y := Digit.Hole.ancestor m t u)
    rw [← site_residue]
    exact hr i
  let X (z : ℕ) := Product.outputStage s (Product.indices q) (batch P n) w c t z
  let F (z : ℕ) := amount v M k p (Product.representative a M (X z-X t))
  have hstep (z : ℕ) (hz : z < t) : |F (z+1)-F z| ≤ C₀*((t-(z+1):ℕ)+1:ℝ)^0*θ^(t-(z+1))*G^(n-z) := by
    refine (Product.representative_amount_diff a M k hp _ _).trans ?_
    rw [sub_sub_sub_cancel_right,Product.representative_congr a M
      (Product.output_stage_step a M (Product.indices q) (batch P n) w c hz)]
    refine (h₁ _ _).trans ?_
    have hy : Product.Placed m (K+2) (l-(z+1)) (Band.Path.placed m c (z+1) w) :=
      ⟨Band.Path.placed_norm_le hc hw (by omega),fun h₀ i j hij =>
        Band.Path.placed_sep hm (by omega) (hd i j hij)⟩
    have he := (h₂ (l-(z+1)) _ hy (fun i => Product.pathInput a M (w i+c) z (batch P n i))).1
    have hg : ∏ i, amount v M l₂ j₂ (Product.pathInput a M (w i+c) z (batch P n i)) ≤
        (∏ i, C₃ i)*G^(n-z) := by
      rw [← growth_prod P (n-z),← prod_mul_distrib]
      exact prod_le_prod₀ (fun _ _ => amount_nonneg ..) fun i _ =>
        h₃ i _ n z (by omega) (ready_mono hz.le (hr' i))
    have hq : θ^(l-(z+1)) ≤ θ^(t-(z+1)) := pow_le_pow_of_le_one hθ.le hθ₁ (by omega)
    rw [pow_zero,mul_one]
    calc
      _ ≤ C₁*(C₂*((∏ i, C₃ i)*G^(n-z))*θ^(t-(z+1))) := by
        refine mul_le_mul_of_nonneg_left (he.trans ?_) hC₁
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg hC₂) hq (by positivity)
          (mul_nonneg hC₂ (mul_nonneg (prod_nonneg fun i _ => hC₃ i) (by positivity)))
      _ = _ := by ring
  have hlast : F t = 0 := by
    change amount v M k p (Product.representative a M (X t-X t)) = 0
    rw [sub_self,rep_zero]
  have he := hsum C₀ hC₀ t n (ht.trans hl) F hstep
  rw [hlast,zero_sub,abs_neg,abs_of_nonneg (amount_nonneg ..)] at he
  rw [clusterRest_stage]
  exact he

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
