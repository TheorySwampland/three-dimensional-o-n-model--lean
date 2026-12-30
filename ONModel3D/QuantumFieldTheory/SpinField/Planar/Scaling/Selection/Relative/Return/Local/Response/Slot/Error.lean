module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Defect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Defect

/-! Bound the slot error for a fixed configuration of marks. The cutoff radius is
a fixed power of the width, and the bound does not depend on the depth. -/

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

open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Letter.Period (seriesPartial)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Family columnLabel insertion insertionInput)

variable {a M} {n q : ℕ} {w : Letter.Period.Neutral s}

private theorem site_one {x : Site} (h : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨n,hn⟩ := StatisticalMechanics.PhaseDiagram.Scalar.exists_distance x
  rw [dist_zero_right] at hn
  have h₀ : n ≠ 0 := fun h' => h (norm_eq_zero.mp (by rw [hn,h',Nat.cast_zero]))
  rw [hn]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀

private theorem inserted_error (h : Available s) {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (P : Fin (q+1) → Label s) (l : Fin (q+1)) (y : Fin (q+1) → Site)
    (hy : Function.Injective y) (t₀ c : ℕ) (L : Fin r → Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∃ N₀ : ℕ, ∀ d ≥ N₀, ∀ (k : ℕ) (x : Site),
      ‖x‖ ≤ b^(k+c) → |∑ i, slotDefect (a := a) (M := M) V P l (k+d)
          (fun i => (width m)^(k+d-t₀) • y i) (L i)
          (blend ((P l).input (k+d)) (linear (S x) (insertionInput w (k+d) i)))| ≤ C*b⁻¹^d := by
  have hb := Smooth.base_one v
  let K := b+∑ i, ‖y i‖
  have hK : 0 ≤ K := by positivity
  have hyK (i) : ‖y i‖ ≤ K := (single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _)
    (mem_univ i)).trans (le_add_of_nonneg_left (by positivity))
  choose T₁ h₁ using fun i : Fin r => Family.insert_expansion a M h P (insertion a M p w h i) l hK t₀ 1 (L i)
  refine ⟨∑ i, |T₁ i|,fun T hT V => ?_⟩
  have hT' (i) : T ≥ T₁ i := (le_abs_self _).trans ((single_le_sum (f := fun i => |T₁ i|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans hT)
  choose C hC N hN using fun i => h₁ i T (hT' i) V
  refine ⟨(∑ i, C i)*b^(t₀+c),mul_nonneg (sum_nonneg fun i _ => hC i) (by positivity),
    t₀+c+univ.sup N,fun d hd k x hx => ?_⟩
  let n' := k+d-t₀
  have hn : k+d = n'+t₀ := by dsimp only [n']; omega
  have hs (u : Site) : ‖(width m)^n' • u‖ = b^n'*‖u‖ := by
    rw [← natCast_zsmul,norm_smul,Int.norm_natCast]
    push_cast
    rfl
  have hY (i) : ‖(width m)^n' • y i‖ ≤ K*b^n' := by
    rw [hs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hyK i) (by positivity)
  have hY' (i j) (hij : i ≠ j) : b^n' ≤ ‖(width m)^n' • y i-(width m)^n' • y j‖ := by
    rw [← smul_sub,hs]
    refine le_mul_of_one_le_right (by positivity) ?_
    exact site_one (sub_ne_zero.mpr fun h => hij (hy h))
  obtain ⟨l',hl₁,hl₂,hl₃⟩ : ∃ l' : ℕ, ‖x‖ ≤ K*b^l' ∧ (b^l' ≤ ‖x‖ ∨ l' = 0) ∧ l' ≤ k+c := by
    by_cases hx₀ : x = 0
    · refine ⟨0,?_,.inr rfl,Nat.zero_le _⟩
      rw [hx₀,norm_zero]
      positivity
    have hx₁ : 1 ≤ ‖x‖ := site_one hx₀
    obtain ⟨l',h₁,h₂⟩ := exists_nat_pow_near hx₁ hb
    refine ⟨l',h₂.le.trans ?_,.inl h₁,(pow_le_pow_iff_right₀ hb).mp (h₁.trans hx)⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _))
      (by positivity)
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  have hNi : N i ≤ univ.sup N := le_sup (f := N) (mem_univ i)
  have hq := hN i (k+d) l' n' (by dsimp only [n']; omega) hn (fun i => (width m)^n' • y i) x
    hY hY' hl₁ hl₂
  rw [slotDefect,slotMap_insert]
  refine hq.trans ?_
  rw [pow_one,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  have h₂ : b⁻¹^(n'-l') ≤ b⁻¹^(d-(t₀+c)) := pow_le_pow_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ hb.le) (by dsimp only [n']; omega)
  refine h₂.trans_eq ?_
  have h₃ : b⁻¹^d = b⁻¹^(d-(t₀+c))*b⁻¹^(t₀+c) := by rw [← pow_add]; congr 1; omega
  rw [h₃,mul_comm (b^(t₀+c)),mul_assoc,← mul_pow,inv_mul_cancel₀ (zero_lt_one.trans hb).ne',one_pow,mul_one]

private theorem mark_error (h : Available s) (P : Fin (q+1) → Label s) (l : Fin (q+1))
    (y : Fin (q+1) → Site) (hy : Function.Injective y) (t₀ : ℕ) (L : Fin r → Dual ℝ B) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∀ N ≥ t₀,
      |∑ i, slotDefect (a := a) (M := M) V P l N (fun i => (width m)^(N-t₀) • y i) (L i)
          (seriesPartial i ((P l).input N))| ≤ C*b⁻¹^N := by
  have hb := Smooth.base_one v
  let K := ∑ i, ‖y i‖
  have hyK (i) : ‖y i‖ ≤ K := single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (mem_univ i)
  let G := (P l).growth
  choose T₁ h₁ using fun i : Fin r => Family.slot_expansion a M h P l (K := K) t₀ (G+1) (L i)
  refine ⟨∑ i, |T₁ i|,fun T hT V => ?_⟩
  have hT' (i) : T ≥ T₁ i := (le_abs_self _).trans ((single_le_sum (f := fun i => |T₁ i|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans hT)
  choose k₁ j₁ hj₁ C₁ hC₁ hc₁ using fun i => h₁ i T (hT' i) V
  choose k₂ j₂ hj₂ C₂ hC₂ hc₂ using fun i => Smooth.rep_amount a M V h.1 (k₁ i) (hj₁ i)
  choose C₃ hC₃ hc₃ using fun i => Smooth.input_growth (M+1) (P l) (k₂ i) (hj₂ i)
  let D (i : Fin r) := C₁ i*(C₂ i*((M+1)*C₃ i))
  have hD (i) : 0 ≤ D i := mul_nonneg (hC₁ i) (mul_nonneg (hC₂ i) (mul_nonneg (by positivity) (hC₃ i)))
  refine ⟨(∑ i, D i)*b^((G+1)*t₀),mul_nonneg (sum_nonneg fun i _ => hD i) (by positivity),fun N hN => ?_⟩
  let n' := N-t₀
  have hn : N = n'+t₀ := by dsimp only [n']; omega
  have hs (u : Site) : ‖(width m)^n' • u‖ = b^n'*‖u‖ := by
    rw [← natCast_zsmul,norm_smul,Int.norm_natCast]
    push_cast
    rfl
  have hY (i) : ‖(width m)^n' • y i‖ ≤ K*b^n' := by
    rw [hs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hyK i) (by positivity)
  have hY' (i j) (hij : i ≠ j) : b^n' ≤ ‖(width m)^n' • y i-(width m)^n' • y j‖ := by
    rw [← smul_sub,hs]
    refine le_mul_of_one_le_right (by positivity) ?_
    exact site_one (sub_ne_zero.mpr fun h => hij (hy h))
  have hrate : ((b^(G+1))⁻¹)^n'*(b^G)^N = b^((G+1)*t₀)*b⁻¹^N := by
    have hb₀ := (zero_lt_one.trans hb).ne'
    have h₂ : (b^(G+1))^N = (b^(G+1))^n'*b^((G+1)*t₀) := by rw [pow_mul,← pow_add,← hn]
    have h₃ : ((b^(G+1))⁻¹)^n' = b^((G+1)*t₀)*((b^(G+1))⁻¹)^N := by
      rw [inv_pow,inv_pow,h₂,mul_inv,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]
    rw [h₃,mul_assoc,← mul_pow,pow_succ b G,mul_inv,mul_comm (b^G)⁻¹,mul_assoc,
      inv_mul_cancel₀ (by positivity),mul_one]
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [slotDefect,slotMap_apply]
  refine (hc₁ i N n' hn _ hY hY' _).trans ?_
  have hx : amount v M (k₁ i) (j₁ i) (Product.representative a M (seriesPartial i ((P l).input N))) ≤
      C₂ i*((M+1)*C₃ i)*(b^G)^N := by
    refine (hc₂ i _).trans ((mul_le_mul_of_nonneg_left ((partial_amount M _ _ i _).trans
      (mul_le_mul_of_nonneg_left (hc₃ i N) (by positivity))) (hC₂ i)).trans_eq (by ring))
  calc
    _ ≤ C₁ i*((b^(G+1))⁻¹)^n'*(C₂ i*((M+1)*C₃ i)*(b^G)^N) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (hC₁ i) (by positivity))
    _ = D i*(((b^(G+1))⁻¹)^n'*(b^G)^N) := by dsimp only [D]; ring
    _ = _ := by rw [hrate]; ring

/-- The insertion near one mark, up to a power of the cutoff radius. -/
theorem slot_error (h : Available s) {he : Outer v} {z : Level s he 3} (p : Projection z)
    {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) (P : Fin (q+1) → Label s) (l : Fin (q+1))
    (y : Fin (q+1) → Site) (hy : Function.Injective y) (t₀ : ℕ) {χ : Vector → ℝ} {ρ : ℝ}
    (hχ : Cutoff χ ρ) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ C ≥ (0:ℝ), ∃ N₀ : ℕ, ∀ d ≥ N₀,
      ∀ k : ℕ, let N := k+d
        let Y := fun i => (width m)^(N-t₀) • y i
        |near a M w L χ k (slotMap P l N Y) ((P l).input N) -
          ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e,
            near a M w (fun i => (L i).comp (LinearMap.mulRight ℝ
              (bandValue (a := a) (M := M) V P l N Y e j))) χ k (rowAt V j N) ((P l).input N)| ≤
          C*b⁻¹^d := by
  have hb := Smooth.base_one v
  obtain ⟨Z,hZ⟩ := exists_nat_ge ρ
  have hZ₁ : (1:ℝ) ≤ Z := hχ.radius.trans hZ
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (Z:ℝ) hb
  obtain ⟨T₁,h₁⟩ := inserted_error (a := a) (M := M) h p w P l y hy t₀ c L
  obtain ⟨T₂,h₂⟩ := mark_error (a := a) (M := M) h P l y hy t₀ L
  obtain ⟨B₀,hB₀⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχ.compact
  have hB : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  refine ⟨max T₁ T₂,fun T hT V => ?_⟩
  obtain ⟨C₁,hC₁,N₁,hc₁⟩ := h₁ T ((le_max_left ..).trans hT) V
  obtain ⟨C₂,hC₂,hc₂⟩ := h₂ T ((le_max_right ..).trans hT) V
  refine ⟨(3*Z)^3*(B₀*C₁)+C₂,by positivity,max N₁ t₀,fun d hd k => ?_⟩
  intro N Y
  rw [defect_split L V P l N Y hχ k Z hZ,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hterm (x) (hx : x ∈ box (Z*(width m)^k)) : |χ (site (width m) k x) *
        ∑ i, slotDefect V P l N Y (L i) (blend ((P l).input N) (linear (S x) (w.centered i)))| ≤
          B₀*(((b^3)^N)⁻¹*(C₁*b⁻¹^d)) := by
      rw [abs_mul]
      refine mul_le_mul (hB₀ _) ?_ (abs_nonneg _) hB
      have hx' : ‖x‖ ≤ b^(k+c) := by
        refine (mem_box_norm.mp hx).trans ?_
        rw [add_comm k c,pow_add]
        push_cast
        exact mul_le_mul_of_nonneg_right hc.le (by positivity)
      have h₃ := hc₁ d ((le_max_left ..).trans hd) k x hx'
      rw [insertion_defect hL,abs_mul,abs_of_nonneg (by positivity)] at h₃
      rwa [← div_eq_inv_mul,le_div_iff₀' (by positivity)]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    have hcard : ((box (Z*(width m)^k)).card:ℝ) ≤ (3*Z)^3*(b^3)^k := by
      rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
      push_cast
      rw [← pow_mul,mul_comm 3 k,pow_mul,← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      have : 1 ≤ (Z:ℝ)*b^k := one_le_mul_of_one_le_of_one_le hZ₁ (one_le_pow₀ hb.le)
      linarith
    have hN : (b^3)^k*((b^3)^N)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact pow_le_pow_right₀ (one_le_pow₀ hb.le) (Nat.le_add_right k d)
    calc
      _ ≤ (3*Z)^3*(b^3)^k*(B₀*(((b^3)^N)⁻¹*(C₁*b⁻¹^d))) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (3*Z)^3*(B₀*C₁)*b⁻¹^d*((b^3)^k*((b^3)^N)⁻¹) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hN
  · refine (hc₂ N (((le_max_right ..).trans hd).trans (Nat.le_add_left d k))).trans
      (mul_le_mul_of_nonneg_left ?_ hC₂)
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hb.le) (Nat.le_add_left d k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
