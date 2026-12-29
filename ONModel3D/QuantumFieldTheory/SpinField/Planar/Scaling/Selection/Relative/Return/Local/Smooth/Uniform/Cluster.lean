module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Uniform.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! A whole cluster of normalized labels, moved along a common ready path,
is the product of the separately moved labels up to a remainder of the same
size as the normalization that is still to be used. -/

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

variable {q : ℕ} {k p : ℕ}

theorem ready_of_shift {D t : ℕ} {x y : Site}
    (h : Band.Path.Ready m D (x+(width m)^t • y) t) : Band.Path.Ready m D x t := by
  intro start n hn hD
  have he := h start n hn hD
  have h₁ : Digit.Hole.ancestor m start (x+(width m)^t • y) =
      Digit.Hole.ancestor m start x + (width m)^n • ((width m)^(t-start-n) • y) := by
    rw [show (width m)^t • y = (width m)^start • ((width m)^n • ((width m)^(t-start-n) • y)) by
      rw [smul_smul,smul_smul,← pow_add,← pow_add]
      congr 2
      omega,Digit.Hole.ancestor_shift]
  have h₂ : Digit.Hole.residue m n (Digit.Hole.ancestor m start (x+(width m)^t • y)) =
      Digit.Hole.residue m n (Digit.Hole.ancestor m start x) := by
    rw [h₁,Digit.Hole.residue,Digit.Hole.residue,Digit.Hole.ancestor_shift,smul_add]
    abel
  rwa [h₂] at he

theorem ready_mono {D i j : ℕ} {x : Site} (hj : i ≤ j) (h : Band.Path.Ready m D x j) :
    Band.Path.Ready m D x i :=
  fun start n hn hD => h start n (hn.trans hj) hD

theorem residue_shift (t : ℕ) (x y : Site) :
    Digit.Hole.residue m t (x+(width m)^t • y) = Digit.Hole.residue m t x := by
  rw [Digit.Hole.residue,Digit.Hole.residue,Digit.Hole.ancestor_shift,smul_add]
  abel

theorem site_residue (t : ℕ) (x u : Site) :
    x+u = (x+Digit.Hole.residue m t u)+(width m)^t • Digit.Hole.ancestor m t u := by
  rw [Digit.Hole.residue]
  abel

theorem radius_mono {i j : ℕ} (h : i ≤ j) : radius m i ≤ radius m j := by
  have hi := Digit.Hole.width_radius m i
  have hj := Digit.Hole.width_radius m j
  have hp : (width m)^i ≤ (width m)^j := pow_le_pow_right₀ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m) h
  rw [← hi,← hj] at hp
  unfold width at hp
  omega

theorem box_mono {i j : ℕ} (h : i ≤ j) {c : Site} (hc : c ∈ box (radius m i)) :
    c ∈ box (radius m j) := by
  rw [mem_box_norm] at hc ⊢
  exact hc.trans (Nat.cast_le.mpr (radius_mono h))

def clusterGrowth (P : Fin q → Label s) : ℕ := ∑ i, (P i).growth

theorem growth_prod (P : Fin q → Label s) (t : ℕ) :
    ∏ i, (b^(P i).growth)^t = (b^clusterGrowth P)^t := by
  rw [prod_pow,prod_pow_eq_pow_sum,clusterGrowth]

/-- The part of a moved cluster not contained in the product of its moved labels. -/
def clusterRest (s : Setup v r) (f : Fin q → Test) (w : Fin q → Site) (u : Site) (t : ℕ) : Test :=
  Band.Path.walk s u t (Product.groupedSeries s (Product.indices q) f w) -
    Product.groupedSeries s (Product.indices q) (fun i => Band.Path.walk s (w i+u) t (f i))
      (Band.Path.placed m (Digit.Hole.residue m t u) t w)

private theorem clusterRest_stage (f : Fin q → Test) (w : Fin q → Site) (u : Site) (t : ℕ) :
    clusterRest s f w u t =
      Product.outputStage s (Product.indices q) f w (Digit.Hole.residue m t u) t 0 -
        Product.outputStage s (Product.indices q) f w (Digit.Hole.residue m t u) t t := by
  rw [clusterRest,Product.output_stage_zero,Product.outputStage,Nat.sub_self,pow_zero,
    one_apply_eq_self]
  congr 1
  · rw [Band.Path.walk,Product.groupedSeries_shift]
    simp only [add_comm]
  · congr 1
    funext i
    rw [Band.Path.walk,Band.Path.walk,site_residue t (w i) u,residue_shift]

private theorem rep_zero (k : ℕ) (p : ℕ) :
    amount v M k p (Product.representative a M (0 : Test)) = 0 := by
  have h := Product.representative_sub a M (0 : Test) 0
  rw [sub_self,sub_self] at h
  rw [h]
  simp only [amount,map_zero,Band.Path.size_zero,sum_const_zero]

theorem rest_growth (h : Available s) (P : Fin q → Label s) (K : ℝ) (D k : ℕ) {p : ℕ}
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
  choose C₃ hC₃ h₃ using fun i => input_walk_growth a M h (P i) D l₂ hj₂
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
