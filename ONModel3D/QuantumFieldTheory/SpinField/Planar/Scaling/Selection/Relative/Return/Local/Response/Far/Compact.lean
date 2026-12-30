module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Family
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Estimate

/-! On compact sets of separated positions the centered insertion and its neutral
part have the same limit. -/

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

open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Mesh Region separated neutral insertionInput remainderInput kernel Grid.point sites)
open Product (joint)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s)

private theorem power_decay (N : ℕ) {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => C*((n+1:ℝ)^N*θ^n)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one N
    (by rwa [abs_of_pos h₀] : |θ| < 1)).comp (tendsto_add_atTop_nat 1)).const_mul (C*θ⁻¹)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem remainder_small (h : Available s) (P : Fin q → Label s) (j : Fin r) (L : Dual ℝ B)
    {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x : Mesh (q+1),
      Grid.point (width m) n x ∈ K → |L (joint a M (Fin.cons (remainderInput p w n j)
        (Smooth.batch P n) : Fin (q+1) → Test) (sites x))| ≤ ε n := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨γ,hγ₃,_,habove⟩ := Smooth.tail_above a M p w h
  let E := Smooth.totalEnergy P
  let Γ : Fin (q+1) → ℝ := Fin.cons γ fun i => (P i).energy
  obtain ⟨T,hT⟩ := (Set.finite_range Γ).bddAbove
  obtain ⟨V⟩ := h.2 (max 3 T) (le_max_left ..)
  have hΓ (i) : Γ i ≤ max 3 T := (hT (Set.mem_range_self i)).trans (le_max_right ..)
  have hsum : ∑ i, Γ i = γ+E := Fin.sum_univ_succ Γ
  obtain ⟨d,R₀,hgeom⟩ := Smooth.depth (one_lt_two.trans v.wide) hK hd
  obtain ⟨N₁,l,i₁,hi₁,H,hH,h₁⟩ := Product.separated a M V h.1 hΓ L R₀
  obtain ⟨N₂,C₂,hC₂,h₂⟩ := Smooth.remainder_amount M p w l hi₁
  obtain ⟨N₃,C₃,hC₃,h₃⟩ := Smooth.batch_amount M P l i₁ hi₁
  let θ := b^(3-γ)
  have hθ₀ : 0 < θ := Real.rpow_pos_of_pos hb₀ _
  have hθ₁ : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  let c := b^(γ+E)
  have hc : 0 < c := Real.rpow_pos_of_pos hb₀ _
  refine ⟨fun n => H*C₂*C₃*c^d*((n+1:ℝ)^(N₁+N₂+N₃)*θ^n),power_decay _ hθ₀ hθ₁ _,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn x hx
  obtain ⟨hr,hs⟩ := hgeom n hn x hx
  have hA (i) : V.Above a M (Γ i) ((Fin.cons (remainderInput p w n j) (Smooth.batch P n) :
      Fin (q+1) → Test) i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Smooth.remainder_above a M p w V (habove V) n j
    · exact Smooth.batch_above a M V P n i
  refine (h₁ (n-d) (sites x) _ hr hs hA).trans ?_
  rw [Fin.prod_univ_succ,hsum]
  have hrate : pathRate m (γ+E) N₁ (n-d) ≤ (n+1:ℝ)^N₁*(c^d*(c⁻¹)^n) := by
    have hp : (b^(-(γ+E)))^(n-d) = c^d*(c⁻¹)^n := by
      rw [Real.rpow_neg hb₀.le]
      change (c⁻¹)^(n-d) = _
      conv_rhs => rw [← Nat.sub_add_cancel hn,pow_add,mul_comm,mul_assoc,← mul_pow,
        inv_mul_cancel₀ hc.ne',one_pow,mul_one]
    rw [pathRate,hp]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (Nat.sub_le n d)) 1
  have hr₃ : pathRate m (-E) N₃ n = (n+1:ℝ)^N₃*(b^E)^n := by rw [pathRate,neg_neg]
  have hθ : c⁻¹*β*b^E = θ := by
    dsimp only [c,θ]
    rw [← Real.rpow_neg hb₀.le,← Real.rpow_add hb₀,← Real.rpow_add hb₀]
    congr 1
    ring
  have hprod := mul_le_mul (h₂ n j) (h₃ n) (prod_nonneg fun _ _ => amount_nonneg ..) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hrate hH) hprod
    (mul_nonneg (amount_nonneg ..) (prod_nonneg fun _ _ => amount_nonneg ..)) (by positivity)).trans_eq ?_
  rw [hr₃,← hθ,mul_pow,mul_pow,pow_add,pow_add]
  ring

theorem insertion_compact (h : Available s) (P : Fin q → Label s) (j : Fin r) (L : Dual ℝ B)
    {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ x : Mesh (q+1),
      Grid.point (width m) n x ∈ K → |L (joint a M (Fin.cons (insertionInput w n j)
        (Smooth.batch P n) : Fin (q+1) → Test) (sites x))-L (kernel a M (Fin.cons (neutral p w j) P)
          (Grid.point (width m) n x))| ≤ ε n := by
  have hb := Smooth.base_one v
  obtain ⟨V⟩ := h.2 3 le_rfl
  have hi : Inner v := V.inside.low V.cutoff
  obtain ⟨ε,hε,h₁⟩ := remainder_small a M p w h P j L hK hd
  obtain ⟨C,hC,h₂⟩ := Smooth.kernel_rapid a M h (Fin.cons (neutral p w j) P) L hK hd one_pos
  refine ⟨fun n => ε n+C*(Smooth.Grid.mesh (width m) n)^(1:ℝ),?_,?_⟩
  · have hm := (Smooth.Grid.tendsto_mesh (by exact_mod_cast hb : 1 < width m)).const_mul C
    rw [mul_zero] at hm
    simpa only [Real.rpow_one,add_zero] using hε.add hm
  filter_upwards [h₁,h₂] with n h₁ h₂ x hx
  have hx' : sites x = Fin.cons (sites x 0) fun i => sites x i.succ :=
    (Fin.cons_self_tail (sites x)).symm
  have hB : Smooth.batch (Fin.cons (neutral p w j) P : Fin (q+1) → Label s) n =
      Fin.cons ((neutral p w j).input n) (Smooth.batch P n) := by
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  have he : joint a M (Fin.cons (insertionInput w n j) (Smooth.batch P n) : Fin (q+1) → Test) (sites x) =
      joint a M (Smooth.batch (Fin.cons (neutral p w j) P : Fin (q+1) → Label s) n) (sites x) +
        joint a M (Fin.cons (remainderInput p w n j) (Smooth.batch P n) : Fin (q+1) → Test) (sites x) := by
    rw [hB,hx',joint_raw,joint_raw,joint_raw,← map_add,← map_add]
    exact (Smooth.insertion_split a M p w hi n j).scalar _
  have hk := h₂ x hx
  rw [Smooth.gridRead,abs_sub_comm] at hk
  rw [he,map_add,add_sub_right_comm,add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x hx) hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
