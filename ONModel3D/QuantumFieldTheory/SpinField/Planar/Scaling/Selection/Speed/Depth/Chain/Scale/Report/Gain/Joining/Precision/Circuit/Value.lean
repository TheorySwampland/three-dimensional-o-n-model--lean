module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Only

/-! Use one common remainder price for every packet size and retain the exact unmarked total. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Recovery.Letter (Word)
open Register (support)
open Calibration.Parent (address Entries)
open Letter.Period.Magnetic.Packing (Grid)
open UniqueCFT.Report (Law)
open Slot (Mass)
open Turn
open Draw (Mark output)
open Raise (Record child_free child_cover laws applyRows fee fee_one)
variable (J : Finset (Grid m))
variable {A : Type} [Fintype A] (a₀ : A) (P L : Site → Word A m → Law A)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hp : ∃ p : ℤ, r = F.period^p)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)
    (M : Finset Site) {w : Mark D} (hc : Draw.Cluster m H w) (hv : Vacancy m M w V)
variable {t C : ℝ} (hS : D ⊆ S) (hq : 0 < q)
    (ha : Fast.On q S d t) (hu : Activity.size U ≤ K) (ht₀ : 0 ≤ t) (hC : 0 ≤ C)
    (hL : ∀ i ∈ M, ∀ w, ∑ a, |(P i w).mass a - (L i w).mass a| ≤ C*t)
variable (x : Bundle.Pair F u r) (p : ∀ Y : Finset Site, Law (↥Y → A)) {T : ℝ}
open Draw (Marked choices mem_choices)
open Raise (Tracks)

def bound (F : Frame κ) (η : Wide) (r K C T : ℝ) (a m : ℕ) :=
  6 * max (max 1 C * fee F η r K m) (Cluster.overhead F η a m * T)

theorem covered_fee (F : Frame κ) (η : Wide) (r K C T : ℝ) (a m : ℕ) :
    max 1 C * fee F η r K m ≤ bound F η r K C T a m := by
  unfold bound
  refine le_trans (le_max_left _ _) (le_mul_of_one_le_left ?_ (by norm_num))
  exact le_trans (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (zero_le_one.trans (fee_one ..))) (le_max_left _ _)

theorem bound_one (F : Frame κ) (η : Wide) (r K C T : ℝ) (a m : ℕ) :
    1 ≤ bound F η r K C T a m :=
  (one_le_mul_of_one_le_of_one_le (le_max_left ..) (fee_one ..)).trans (covered_fee ..)

def value (q : ℝ) (Y : Finset Site) (e : Marked) :
    Activity A (Space F (r*(1/2+δ)) r Y) Y :=
  if h : Draw.Cluster m H e.2 ∧ output m e.2 = Y then
    if hs : size e.1 = 1 then original_change g η J a₀ P L ht hr hp d U h.1 hs h.2
    else cast (congrArg (fun Z => Activity A (Space F (r*(1/2+δ)) r Z) Z) h.2)
      (joined g η J a₀ P L ht hr hp d U h.1 M q x (p (output m e.2)))
  else 0

theorem value_total (q : ℝ) (he : output m w = Y) :
    ∑ c, value g η J a₀ P L ht hr hp d U M x p q Y ⟨D,w⟩ c =
      if size D = 1 then 0 else part g η q x hc he := by
  subst Y
  rw [value,dite_eq_left (And.intro hc rfl)]
  by_cases hs : size D = 1
  · rw [dite_eq_left hs,ite_eq_left hs]
    exact original_zero g η J a₀ P L ht hr hp d U hc hs rfl
  rw [dite_eq_right hs,ite_eq_right hs]
  exact joined_total g η J a₀ P L ht hr hp d U hc M q x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
