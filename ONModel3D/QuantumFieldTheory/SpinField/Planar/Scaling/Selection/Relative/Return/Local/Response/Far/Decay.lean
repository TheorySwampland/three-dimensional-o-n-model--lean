module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Family.Full
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Step
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Center

/-! A centered insertion far from a cluster decays with the energy of the insertion
and one gap more, since the constant part of the cluster does not see it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

open Meet.Restart.Layer (shift_unit unitTest)
open Smooth (Available Family)
open Product (indices groupedSeries representative stage joint)

local notation "e₀" => (embed (unitTest v.estimates) : Test)

variable {q : ℕ}

theorem far_decay (h : Available s) (O : Family a M)
    (h₀ : ∀ n, a.eval M (reading s.dynamics.Q (O.input n)) = 0) (P : Fin q → Family a M)
    {K : ℝ} (hK : 0 ≤ K) (e : ℕ) (L : Dual ℝ B) :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ (n l n' : ℕ), l+N ≤ n' → l ≤ n → n ≤ l+e →
      ∀ (z : Site) (w : Fin q → Site), ‖z‖ ≤ K*b^n' → b^n' ≤ ‖z‖ →
      (∀ i, ‖w i‖ ≤ K*b^l) → (∀ i j, i ≠ j → b^l ≤ ‖w i-w j‖) →
      |L (joint a M (Fin.cons (O.input n) (Family.batch P n) : Fin (q+1) → Test) (Fin.cons z w))| ≤
        C*(b^(-(O.energy+δ)))^(n'-l) := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  have hm : 1 ≤ m := by
    have h₂ : 2 < width m := by exact_mod_cast v.wide
    unfold width at h₂
    omega
  obtain ⟨V⟩ := h.2 (max 3 O.energy) (le_max_left _ _)
  obtain ⟨δ₀,hδ₀,hδ₁,hcenter⟩ := center_above V a M
  let γ : Fin 2 → ℝ := ![δ₀,O.energy]
  have hγ (i) : γ i ≤ max 3 O.energy := by
    fin_cases i
    · exact (hδ₁.trans (by norm_num)).trans (le_max_left _ _)
    · exact le_max_right _ _
  let δ := δ₀/2
  have hδ : 0 < δ := half_pos hδ₀
  let κ := b^(-(O.energy+δ))
  have hκ : 0 < κ := Real.rpow_pos_of_pos hb₀ _
  obtain ⟨A₀,hA₀⟩ := exists_nat_ge (O.energy+δ)
  have hA : (b^A₀)⁻¹ ≤ κ := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hb₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hb.le (neg_le_neg hA₀)
  let D := 2*(2+q)+2
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := Smooth.Family.full_descent a M h ![O] P hK D e A₀ L
  obtain ⟨N₂,l₂,j₂,hj₂,H,hH,h₂⟩ := Product.separated a M V h.1 hγ L ((K+2)*b)
  obtain ⟨l₃,j₃,hj₃,E,hE,he⟩ := Product.center_priced s M l₂ hj₂
  obtain ⟨C₃,hC₃,h₃⟩ := Smooth.Family.cluster_full a M h P K D l₃ hj₃
  obtain ⟨C₄,hC₄,h₄⟩ := O.grows D l₂ hj₂
  obtain ⟨F,hF,hF',_⟩ := Smooth.forced_sum (Real.rpow_nonneg hb₀.le (-δ)) zero_lt_one
    (by rw [mul_one]; exact Real.rpow_lt_one_of_one_lt_of_neg hb (neg_neg_of_pos hδ)) N₂
  let G₀ := (b^Smooth.Family.clusterGrowth P)^e
  let G₁ := (b^O.growth)^e
  refine ⟨δ,hδ,C₁+H*F*((E*(C₃*G₀))*(C₄*G₁))*κ⁻¹,by positivity,N₁+1,?_⟩
  intro n l n' hl hln hn z w hz hz' hw hw'
  let X : Fin 2 → Site := ![0,z]
  have hX (i) : ‖X i‖ ≤ K*b^n' := by
    fin_cases i
    · change ‖(0:Site)‖ ≤ _
      rw [norm_zero]
      positivity
    · exact hz
  have hX' (i j) (hij : i ≠ j) : b^n' ≤ ‖X i-X j‖ := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change b^n' ≤ ‖0-z‖
      rwa [zero_sub,norm_neg]
    · change b^n' ≤ ‖z-0‖
      rwa [sub_zero]
    · exact (hij rfl).elim
  obtain ⟨c,hc,hc'⟩ := Band.Path.common hm n' (Fin.append X fun j => X 0+w j)
  have hr (i) : Band.Path.Ready m D (X i+c) n' := by
    simpa only [Fin.append_left] using hc' (Fin.castAdd q i)
  have hrw (i) : Band.Path.Ready m D (w i+(X 0+c)) l := by
    have hi := hc' (Fin.natAdd 2 i)
    rw [Fin.append_right] at hi
    rw [← add_assoc,add_comm (w i)]
    exact Smooth.ready_mono (by omega) hi
  let x := groupedSeries s (indices q) (Family.batch P n) w
  let f : Fin 2 → Test := Fin.cons x (Family.batch ![O] n)
  let g (i) := representative a M (Band.Path.walk s (X i+c) l (f i))
  let y := Band.Path.placed m c l X
  let k := n'-l-1
  have hk : n'-l = k+1 := by dsimp only [k]; omega
  have hd : |L (joint a M f X)-L (stage a M (indices 2) f X c l)| ≤ C₁*((b^A₀)⁻¹)^(n'-l) :=
    h₁ n l n' (by omega) hln (by omega) X w c hc hX hX' hw hw' hr hrw
  have hs : stage a M (indices 2) f X c l = joint a M g y := Product.stage_eq a M _ f X c l
  let g₀ := g 0-reading s.dynamics.Q (g 0) • e₀
  have hy : y = ![y 0,y 1] := (List.ofFn_inj.mp rfl)
  have hg : g = ![g 0,g 1] := (List.ofFn_inj.mp rfl)
  have hzero : a.eval M (reading s.dynamics.Q (g 1)) = 0 := (walk_reading a M _ _ _).trans (h₀ n)
  have hc₀ : joint a M g y = joint a M ![g₀,g 1] y := by
    rw [hy]
    conv_lhs => rw [hg]
    exact (joint_center a M _ _ _ _ hzero).symm
  have hrad (i) : ‖y i‖ ≤ (K+2)*b*b^k := by
    refine (Band.Path.placed_norm_le hc hX (by omega) i).trans_eq ?_
    rw [hk,pow_succ]
    ring
  have hgap (i j) (hij : i ≠ j) : b^k ≤ ‖y i-y j‖ := by
    refine le_trans ?_ (Band.Path.placed_sep hm (by omega) (hX' i j hij))
    rw [hk,pow_succ]
    have h₂ : (2:ℝ) < b := v.wide
    have : 0 ≤ b^k := by positivity
    nlinarith
  have habove (i) : V.Above a M (γ i) ((![g₀,g 1] : Fin 2 → Test) i) := by
    fin_cases i
    · exact hcenter (g 0)
    · exact Smooth.above_rep a M V ((O.above V n).walk _ _)
  have hlast := h₂ k y ![g₀,g 1] hrad hgap habove
  have hge : (b^Smooth.Family.clusterGrowth P)^(n-l) ≤ G₀ :=
    pow_le_pow_right₀ (one_le_pow₀ hb.le) (by omega)
  have hge' : (b^O.growth)^(n-l) ≤ G₁ := pow_le_pow_right₀ (one_le_pow₀ hb.le) (by omega)
  have hz₀ : amount v M l₂ j₂ g₀ ≤ E*(C₃*G₀) := by
    have h₅ := h₃ (X 0+c) w n l hln hw hw' hrw
    exact (he (g 0)).trans (mul_le_mul_of_nonneg_left
      (h₅.trans (mul_le_mul_of_nonneg_left hge hC₃)) hE)
  have hz₁ : amount v M l₂ j₂ (g 1) ≤ C₄*G₁ :=
    (h₄ (X 1+c) n l hln (Smooth.ready_mono (by omega) (hr 1))).trans
      (mul_le_mul_of_nonneg_left hge' hC₄)
  have hrate : pathRate m (∑ i, γ i) N₂ k ≤ F*κ^k := by
    have hq := hF' k
    rw [mul_one] at hq
    have hsum : b^(-∑ i, γ i) = b^(-δ)*κ := by
      rw [← Real.rpow_add hb₀,Fin.sum_univ_two]
      congr 1
      change -(δ₀+O.energy) = -(δ₀/2)+-(O.energy+δ₀/2)
      ring
    rw [pathRate,hsum,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  have htail : |L (joint a M g y)| ≤ H*F*((E*(C₃*G₀))*(C₄*G₁))*κ⁻¹*κ^(n'-l) := by
    rw [hc₀]
    refine hlast.trans ?_
    rw [Fin.prod_univ_two,hk,pow_succ]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hrate hH) (mul_le_mul hz₀ hz₁ (amount_nonneg ..)
      (by positivity)) (mul_nonneg (amount_nonneg ..) (amount_nonneg ..)) (by positivity)).trans_eq ?_
    field_simp
  have hj : joint a M (Fin.cons (O.input n) (Family.batch P n) : Fin (q+1) → Test) (Fin.cons z w) =
      joint a M f X := by
    rw [joint_front]
    congr 1
    exact (List.ofFn_inj.mp rfl)
  rw [hj]
  have hsub := abs_add_le (L (joint a M f X)-L (stage a M (indices 2) f X c l))
    (L (stage a M (indices 2) f X c l))
  rw [sub_add_cancel,hs] at hsub
  rw [hs] at hd
  refine hsub.trans ((add_le_add (hd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hA _) hC₁)) htail).trans_eq (add_mul ..).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
