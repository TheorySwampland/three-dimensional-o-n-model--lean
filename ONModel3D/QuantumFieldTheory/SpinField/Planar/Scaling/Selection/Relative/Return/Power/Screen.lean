module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separating panel has precision proportional to the shell
parameter. Its information error decays at any prescribed inverse
power, with a quadratic dependence on the number of covering cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen

open Filter Finset StatisticalMechanics UniqueCFT.Entropy NonGaussian
open Scaling.Equator.Window
open Ramp (Panel truth)
open Stress.Fixed.Construction.Mesh.Root.Block
open Recovery.Block.Screen (clip cost localLaw Transfer Separates)
open Recovery.Block.Height (cap cap_ge)
open Recovery.Relay.Screen (Rectangular)
open scoped ENNReal

variable {ν : Ramp.Channel.State}

/-- The local error pays for all disclosure histories at each cube. -/
def Offer (ν : Ramp.Channel.State) (k : ℕ) : Prop :=
  ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ m : ℕ,
    ∀ᶠ L : ℝ in atTop, ∀ᶠ r : ℕ in atTop,
    ∀ T : Finset Site, T.card ≤ m → Recovery.Block.Cover.bounded T r →
      ∀ Z : Finset Site, Rectangular T r Z →
        ∃ Y : Panel, Y.Fits (Recovery.Block.Screen.region T (2*r)) (D*L) ∧ ∀ c ∈ T, ∀ U ⊆ T,
          cost (localLaw c r) (boxSum ν r) c r
            ((Z ∪ Recovery.Block.Screen.region U r) ∩ move c (box (2*r))) (clip Y (move c (box (2*r)))) ≤
              C*((m:ℝ)+1)/L^k

theorem offer {k : ℕ} (hA : Power.Average ν k) : Offer ν k := by
  obtain ⟨n,_,h⟩ := hA
  obtain ⟨C,hC,hV⟩ := h (cap 343 n) (cap_ge 343 n) (Band.margin n) (Band.margin_pos n)
  let G : ℝ := (2:ℝ)^343*C
  have hG : 0 < G := by positivity
  refine ⟨1+G,cap 343 n,le_add_of_nonneg_right hG.le,cap_ge 343 n,?_⟩
  intro m
  filter_upwards [hV,eventually_ge_atTop (1:ℝ)] with L hR hL
  filter_upwards [hR,eventually_gt_atTop (0:ℕ)] with r hR' hr T hc hT Z ht
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have he : ((m * 2 ^ 343 : ℕ) : ℝ) * (C / L^k) < (1+G)*((m:ℝ)+1)/L^k := by
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (pow_pos hL₀ _),
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    calc
      (m:ℝ) * 2^343 * C = G * m := by dsimp only [G]; rw [mul_assoc,mul_comm (m:ℝ)]
      _ < G * ((m:ℝ)+1) := mul_lt_mul_of_pos_left (lt_add_one _) hG
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  exact common hc hT ht hr hL (by positivity) (by positivity) he
    (show Band.Offered ν n (cap 343 n) (Band.margin n) L r (ENNReal.ofReal (C/L^k)) from hR')

/-- The panel is chosen after the covering cubes and the base record.
The same panel works for all separated pairs. -/
def Uniform (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) : Prop :=
  ∃ C D : ℝ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ m : ℕ,
    ∀ᶠ L : ℝ in atTop, ∀ᶠ r : ℕ in atTop,
    ∀ T : Finset Site, T.card ≤ m → Recovery.Block.Cover.bounded T r →
      ∀ Z : Finset Site, Rectangular T r Z →
        ∃ Y : Panel, Y.Fits (Recovery.Block.Screen.region T (2*r)) (D*L) ∧ ∀ A B V : Finset Site,
          Separates T r A B V →
          cmi (Ramp.White.table hν (boxSum ν r)).H (truth B) (truth Z ∪ Y.read) (truth A) ≤
            C*((m:ℝ)+1)^2/L^k

theorem uniform (hν : IsFreeBoundaryState betaChi ν) {k : ℕ}
    (hc : Transfer ν) (hs : Offer ν k) : Uniform hν k := by
  obtain ⟨M,hM,hTransfer⟩ := hc
  obtain ⟨C,D,hC,hD,hOffer⟩ := hs
  have hMC : 0 ≤ M*C := mul_nonneg hM.le (zero_le_one.trans hC)
  refine ⟨1+M*C,D,le_add_of_nonneg_right hMC,hD,?_⟩
  intro m
  filter_upwards [hOffer m,eventually_ge_atTop (1:ℝ)] with L hL hL₁
  filter_upwards [hTransfer,hL] with r hr hg
  intro T ht hT Z hz
  obtain ⟨Y,hY,hc⟩ := hg T ht hT Z hz
  refine ⟨Y,hY,?_⟩
  intro A B V hSep
  apply Recovery.Relay.Screen.close hν hSep
  let e : ℝ := C*((m:ℝ)+1)/L^k
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hp (c) (hc' : c ∈ T) (U) (hu : U ⊆ T) :
      cost ν (boxSum ν r) c r ((Z ∪ Recovery.Block.Screen.region U r) ∩ move c (box (2*r)))
        (clip Y (move c (box (2*r)))) ≤ M * e := by
    have hw := hr c ((Z ∪ Recovery.Block.Screen.region U r) ∩ move c (box (2*r))) inter_subset_right
      (clip Y (move c (box (2*r)))) inter_subset_right
      (fun _ hi => (hY.2 _ (mem_inter.mp hi).1).1)
    exact hw.trans (mul_le_mul_of_nonneg_left (hc c hc' U hu) hM.le)
  refine (Recovery.Relay.Screen.chain hν hSep.2.1 hp).trans ?_
  have hcard : (T.card:ℝ) ≤ (m:ℝ)+1 :=
    (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)
  calc
    _ ≤ ((m:ℝ)+1) * (M * e) := mul_le_mul_of_nonneg_right hcard (by dsimp [e]; positivity)
    _ = M*C*((m:ℝ)+1)^2/L^k := by dsimp [e]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) (by positivity)

theorem free (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) : Uniform hν k :=
  uniform hν (Recovery.Block.Transfer.bound hν Current.bounded_twist) (offer (Power.average_free hν k))

theorem rectangular_of_disjoint {T Z : Finset Site} {r : ℕ}
    (hT : Recovery.Block.Cover.bounded T r) (hZ : Disjoint Z (Recovery.Block.Screen.region T (2*r))) :
    Rectangular T r Z := by
  intro c hc U hU
  have hs : move c (box (2*r)) ⊆ Recovery.Block.Screen.region T (2*r) := fun _ hx =>
    mem_biUnion.mpr ⟨c,hc,hx⟩
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hZ.mono_right hs),empty_union]
  exact Recovery.Block.Cover.clipped hT hU c

theorem cmi_with_base (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} {A B Z : Finset Site}
    (hZ : Z ⊆ B) (Y : Panel) :
    let H := (Ramp.White.table hν (boxSum ν r)).H
    cmi H (truth B) Y.read (truth A) =
      cmi H (truth Z) Y.read (truth A) + cmi H (truth B) (truth Z ∪ Y.read) (truth A) := by
  dsimp only
  let H := (Ramp.White.table hν (boxSum ν r)).H
  have hu : truth Z ∪ truth B = truth B := union_eq_right.mpr (image_subset_image hZ)
  calc
    cmi H (truth B) Y.read (truth A) = cmi H (truth A) Y.read (truth Z ∪ truth B) := by
      rw [hu,cmi_symm H (truth B) Y.read (truth A)]
    _ = _ := by rw [cmi_chain, union_comm Y.read (truth Z), cmi_symm H (truth A) Y.read (truth Z),
      cmi_symm H (truth A) (truth Z ∪ Y.read) (truth B)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Screen
end
