module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Threshold
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Price.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Cluster.Step

/-! Every distant label leaves the cluster with an error smaller than any
given power of the outer scale. Each peeling step sees comparable distances
only, although the cluster itself may be much smaller than the outer scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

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

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Band.Path (reportDivisor reportIndex report_gap)
open Meet.Reading

variable {p q : ℕ}

/-- The cluster sits near `u`, away from all distant sites at the scale `b^n`. -/
structure Around (m : ℕ) (K : ℝ) (n : ℕ) (y : Fin p → Site) (u : Site) (w : Fin q → Site) : Prop where
  radius : ∀ i, ‖y i‖ ≤ K*(width m:ℝ)^n
  center : ‖u‖ ≤ K*(width m:ℝ)^n
  gap : ∀ i j, i ≠ j → (width m:ℝ)^n/2 ≤ ‖y i-y j‖
  away : ∀ i, (width m:ℝ)^n/2 ≤ ‖y i-u‖
  small : ∀ j, ‖w j‖ ≤ (width m:ℝ)^(n+1)/4

variable (v) in
def supply (M l j : ℕ) (H : List (Fin p)) (f : Fin p → Test)
    (h : Fin q → Test) : ℝ :=
  (H.map fun i => amount (r := r) v M l j (f i)).prod * ∏ i, amount (r := r) v M l j (h i)

private theorem rest_site {K : ℝ} {n : ℕ} {y : Fin p → Site} {u : Site} {w : Fin q → Site}
    (hy : Around m K n y u w) (H : List (Fin p)) (i : Fin p) (hi : i ∉ H)
    (hb : (2:ℝ) ≤ width m) {z : Fin p ⊕ Fin q} (hz : z ∈ rest (q := q) H) :
    (width m:ℝ)^n/2 ≤ ‖restSite (m := m) y u w i z‖ ∧
      ‖restSite (m := m) y u w i z‖ ≤ (2*K+1)*(width m:ℝ)^(n+1) := by
  have hp : 0 ≤ (width m:ℝ)^n := by positivity
  have hw : ‖((width m:ℕ):ℤ)‖ = (width m:ℝ) := by
    rw [Int.norm_natCast]
  have hs (x : Site) : ‖width m • x‖ = (width m:ℝ)*‖x‖ := by
    rw [← natCast_zsmul,norm_smul,hw]
  have hd (x x' : Site) (hx : ‖x‖ ≤ K*(width m:ℝ)^n) (hx' : ‖x'‖ ≤ K*(width m:ℝ)^n) :
      ‖width m • (x-x')‖ ≤ 2*K*(width m:ℝ)^(n+1) := by
    rw [hs,pow_succ]
    calc
      _ ≤ (width m:ℝ)*(K*(width m:ℝ)^n+K*(width m:ℝ)^n) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hx hx')) (by positivity)
      _ = _ := by ring
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    change _ ≤ ‖width m • (y j-y i)‖ ∧ ‖width m • (y j-y i)‖ ≤ _
    refine ⟨?_,(hd _ _ (hy.radius j) (hy.radius i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    rw [hs]
    have hg := hy.gap j i fun h => hi (h ▸ hj)
    nlinarith
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    change _ ≤ ‖width m • (u-y i)+w j‖ ∧ ‖width m • (u-y i)+w j‖ ≤ _
    have h₁ := hy.small j
    constructor
    · have h₂ := hy.away i
      rw [norm_sub_rev] at h₂
      have h₃ : ‖width m • (u-y i)‖ - ‖w j‖ ≤ ‖width m • (u-y i)+w j‖ := by
        simpa only [sub_neg_eq_add,norm_neg] using norm_sub_norm_le (width m • (u-y i)) (-w j)
      rw [hs] at h₃
      rw [pow_succ] at h₁
      nlinarith
    · refine (norm_add_le _ _).trans ((add_le_add (hd _ _ hy.center (hy.radius i)) h₁).trans ?_)
      have : 0 ≤ (width m:ℝ)^(n+1) := by positivity
      nlinarith

private theorem supply_nonneg (M l j : ℕ) (H : List (Fin p)) (f : Fin p → Test) (h : Fin q → Test) :
    0 ≤ supply v M l j H f h := by
  refine mul_nonneg (List.prod_nonneg fun z hz => ?_) (prod_nonneg fun _ _ => amount_nonneg ..)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact amount_nonneg ..

theorem supply_mono {M l j l' j' : ℕ} (hj : 2 ≤ j) (hl : l ≤ l') (hj' : j ≤ j')
    (H : List (Fin p)) (f : Fin p → Test) (h : Fin q → Test) :
    supply v M l j H f h ≤ supply v M l' j' H f h := by
  refine mul_le_mul (List.prod_map_le_prod_map₀ _ _ (fun _ _ => amount_nonneg ..)
    fun i _ => amount_mono hj hj' hl _) (prod_le_prod₀ (fun _ _ => amount_nonneg ..)
      fun i _ => amount_mono hj hj' hl _) (prod_nonneg fun _ _ => amount_nonneg ..) ?_
  refine List.prod_nonneg fun z hz => ?_
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact amount_nonneg ..

private theorem rest_supply (M l j : ℕ) (H : List (Fin p)) (f : Fin p → Test) (h : Fin q → Test) :
    ((rest (q := q) H).map fun i => amount v M l j (Sum.elim f h i)).prod = supply v M l j H f h := by
  rw [rest,List.map_append,List.prod_append,List.map_map,List.map_map,supply,← indices_prod]
  rfl

private theorem rest_nodup {H : List (Fin p)} (hH : H.Nodup) : (rest (q := q) H).Nodup := by
  refine (hH.map Sum.inl_injective).append (indices_nodup.map Sum.inr_injective) ?_
  intro z hz hz'
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨_,_,h⟩ := List.mem_map.mp hz'
  exact Sum.inr_ne_inl h

private theorem shift_cost {K : ℝ} (_hK : 0 ≤ K) (hb : 1 ≤ b) (M k n : ℕ) {j : ℕ} (hj : 2 ≤ j)
    {z : Site} (hz : ‖z‖ ≤ K*b^n) (x : Test) :
    amount v M k j (linear (S z) x) ≤
      4*2^k*(K+2)^(k+1)*(b^(k+1))^n*amount v M (k+1) j x := by
  refine (shift_amount v M k hj z x).trans (mul_le_mul_of_nonneg_right ?_ (amount_nonneg ..))
  have h : ‖z‖+2 ≤ (K+2)*b^n := by
    have := one_le_pow₀ hb (n := n)
    nlinarith
  calc
    _ ≤ 4*2^k*((K+2)*b^n)^(k+1) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n]; ring

private theorem split_decay (s : Setup v r) (M : ℕ) {K : ℝ} (i : Fin p)
    (H : List (Fin p)) (hH : (i::H).Nodup) (k : ℕ) {j : ℕ} (hj : 2 ≤ j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ l j' : ℕ, 2 ≤ j' ∧ ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ (y : Fin p → Site) (u : Site)
      (w : Fin q → Site), Around m K n y u w → ∀ (f : Fin p → Test) (h : Fin q → Test),
        amount v M k j (splitError s (rest H) (f i) (Sum.elim f h) (restSite (m := m) y u w i)) ≤
          C*θ^n*(amount v M l j' (f i)*supply v M l j' H f h) := by
  have hb : (2:ℝ) < b := v.wide
  obtain ⟨hi,hH'⟩ := List.nodup_cons.mp hH
  obtain ⟨w₀,hw⟩ := common_decay m (one_lt_two.trans hb) hθ
  obtain ⟨K₀,hK₀⟩ := exists_nat_ge ((2*K+1)*(2*b))
  obtain ⟨l,j',hj',C,hC,he⟩ := splitError_amount s (rest (q := q) H) (rest_nodup hH') K₀ M k j w₀ hj
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp he
  let D := (Jet.box (Fin r) M).sup Finsupp.degree
  have hm : 1 ≤ m := by
    have h : 2 < width m := by exact_mod_cast hb
    unfold width at h
    omega
  obtain ⟨N,_,hn⟩ := report_gap hm m D j₀
  refine ⟨l,j',hj',C*(reportDivisor m D:ℝ)^w₀,by positivity,N,fun n hn' y u w hy f h => ?_⟩
  have hl := hn n hn'
  have hx := hj₀ (reportIndex m m D n) (Band.Path.reportIndex_ge hl) (f i) (Sum.elim f h)
    (restSite (m := m) y u w i) ?_ ?_
  · rw [rest_supply] at hx
    refine hx.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg (amount_nonneg ..) (supply_nonneg ..)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw D n) hC
  · intro z hz z' hz'
    have h₁ := (rest_site hy H i hi hb.le hz).2
    have h₂ := (rest_site hy H i hi hb.le hz').1
    refine h₁.trans (le_trans ?_ (mul_le_mul hK₀ h₂ (by positivity) (by positivity)))
    rw [pow_succ]
    exact le_of_eq (by ring)
  · intro d hd z hz
    have hh := divisor_mono m (le_sup (f := Finsupp.degree) hd)
    have hc : reportDivisor m d.degree*(j₀+1) ≤ (width m)^n := (Nat.mul_le_mul_right _ hh).trans hl
    have hr : reportIndex m m D n ≤ reportIndex m m d.degree n :=
      Nat.div_le_div_left hh (by unfold reportDivisor; positivity)
    exact ((Nat.cast_le.mpr (threshold_mono m K₀ d.degree hr)).trans_lt
      (Band.Path.threshold_lt hc)).trans_le (rest_site hy H i hi hb.le hz).1

theorem cluster_decay (s : Setup v r) (M : ℕ) {K : ℝ} (hK : 0 ≤ K) (H : List (Fin p))
    (hH : H.Nodup) (k : ℕ) {j : ℕ} (hj : 2 ≤ j) {θ : ℝ} (hθ : 0 < θ) :
    ∃ l j' : ℕ, 2 ≤ j' ∧ ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ (y : Fin p → Site) (u : Site)
      (w : Fin q → Site), Around m K n y u w → ∀ (f : Fin p → Test) (h : Fin q → Test),
        amount v M k j (clusterError s H f y (groupedSeries s (indices q) h w) u) ≤
          C*θ^n*supply v M l j' H f h := by
  have hb : (2:ℝ) < b := v.wide
  have hb₁ : 1 ≤ b := (one_lt_two.trans hb).le
  induction H generalizing k j θ with
  | nil =>
    refine ⟨k,j,hj,0,le_rfl,0,fun n _ y u w _ f h => ?_⟩
    rw [clusterError_nil,zero_mul,zero_mul]
    simp only [amount,map_zero,Band.Path.size_zero v,sum_const_zero,le_refl]
  | cons i H ih =>
    have hθ₁ : 0 < θ/b^(k+1) := by positivity
    have hθ₂ : 0 < θ/b^(k+2) := by positivity
    obtain ⟨l₁,j₁,hj₁,C₁,hC₁,N₁,h₁⟩ := split_decay (q := q) (K := K) s M i H hH (k+1) hj hθ₁
    obtain ⟨l₂,j₂,hj₂,C₂,hC₂,N₂,h₂⟩ := ih (List.nodup_cons.mp hH).2 (k+1) (j := 2*j) (by omega) hθ₂
    obtain ⟨l₃,j₃,hj₃,C₃,hC₃,h₃⟩ := posterior_amount s M (k+1+1) (p := 2*j) (by omega)
    obtain ⟨C₄,hC₄,h₄⟩ := blend_amount (r := r) v M k hj
    let l := max l₁ (max l₂ l₃)
    let j' := max j₁ (max j₂ j₃)
    let Z₁ := 4*2^k*(K+2)^(k+1)
    let Z₂ := 4*2^(k+1)*(K+2)^(k+1+1)
    refine ⟨l,j',hj₁.trans (le_max_left ..),Z₁*C₁+C₄*(Z₂*C₃*C₂),by positivity,max N₁ N₂,?_⟩
    intro n hn y u w hy f h
    let a₀ := amount v M l j' (f i)
    let b₀ := supply v M l j' H f h
    have ha₀ : 0 ≤ a₀ := amount_nonneg ..
    have hb₀ : 0 ≤ b₀ := supply_nonneg ..
    have hs : supply v M l j' (i::H) f h = a₀*b₀ := by
      simp only [supply,List.map_cons,List.prod_cons,a₀,b₀,mul_assoc]
    rw [clusterError_cons,hs]
    refine (amount_add v M k hj _ _).trans ?_
    rw [add_mul,add_mul]
    refine add_le_add ?_ ?_
    · refine (shift_cost hK hb₁ M k n hj (hy.radius i) _).trans ?_
      have h' := h₁ n ((le_max_left ..).trans hn) y u w hy f h
      have hu : amount v M l₁ j₁ (f i)*supply v M l₁ j₁ H f h ≤ a₀*b₀ :=
        mul_le_mul (amount_mono hj₁ (le_max_left ..) (le_max_left ..) _)
          (supply_mono hj₁ (le_max_left ..) (le_max_left ..) H f h) (supply_nonneg ..) ha₀
      calc
        _ ≤ Z₁*(b^(k+1))^n*(C₁*(θ/b^(k+1))^n*(a₀*b₀)) := mul_le_mul_of_nonneg_left
          (h'.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)
        _ = Z₁*C₁*(b^(k+1)*(θ/b^(k+1)))^n*(a₀*b₀) := by rw [mul_pow]; ring
        _ = _ := by rw [mul_div_cancel₀ _ (by positivity : b^(k+1) ≠ 0)]
    · refine (h₄ _ _).trans ?_
      have h' := h₂ n ((le_max_right ..).trans hn) y u w hy f h
      have hv : supply v M l₂ j₂ H f h ≤ b₀ := supply_mono hj₂
        ((le_max_left ..).trans (le_max_right ..)) ((le_max_left ..).trans (le_max_right ..)) H f h
      have hu : amount v M (k+1) (2*j) (linear (S (y i)) (posterior s (f i))) ≤
          Z₂*(b^(k+1+1))^n*(C₃*a₀) := by
        refine (shift_cost hK hb₁ M (k+1) n (by omega) (hy.radius i) _).trans ?_
        refine mul_le_mul_of_nonneg_left ((h₃ _).trans (mul_le_mul_of_nonneg_left ?_ hC₃))
          (by positivity)
        exact amount_mono hj₃ ((le_max_right ..).trans (le_max_right ..))
          ((le_max_right ..).trans (le_max_right ..)) _
      calc
        _ ≤ C₄*((Z₂*(b^(k+1+1))^n*(C₃*a₀))*(C₂*(θ/b^(k+2))^n*b₀)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hu (h'.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
            (amount_nonneg ..) (by positivity)) hC₄
        _ = C₄*(Z₂*C₃*C₂)*(b^(k+2)*(θ/b^(k+2)))^n*(a₀*b₀) := by rw [mul_pow]; ring
        _ = _ := by rw [mul_div_cancel₀ _ (by positivity : b^(k+2) ≠ 0)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
