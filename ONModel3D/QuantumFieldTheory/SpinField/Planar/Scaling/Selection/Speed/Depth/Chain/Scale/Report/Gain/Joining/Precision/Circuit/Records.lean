module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Law

/-! Convergence of all choices of active and vacant inputs, including the occupied rule change. -/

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

open Filter
open scoped Topology
variable {ι : Type} {f : Filter ι}
    {d' : ι → Entries A F (r*(1/2+δ)) r} {P' : ι → Site → Word A m → Law A}
    {x' : ι → Bundle.Pair F u r}
    (hd' : Tendsto d' f (𝓝 d)) (hx' : Tendsto x' f (𝓝 x))
    (hP' : ∀ z w a, Tendsto (fun j => (P' j z w).mass a) f (𝓝 ((P z w).mass a)))


include hd' hP' in
theorem row_limit :
    Tendsto (fun j => row g η J a₀ (P' j) L ht hr hp (d' j) U hc hv) f
      (𝓝 (row g η J a₀ P L ht hr hp d U hc hv)) := by
  unfold row
  refine apply_limit (missing m w V) _ ?_ ?_
  · exact fun z i a => hP' i.val (Raise.word (hc.1.mono hv.1) a₀ z i.val) a
  exact fun z => tendsto_raw g η (hc.1.mono hv.1) ht (child_free J _ _) hr hp
    (places g hc.1 hv.1 w) (child_cover J _ _) d U hd' z

include hd' hP' in
theorem scatter_limit :
    Tendsto (fun j => scatter g η J a₀ (P' j) L ht hr hp (d' j) U hc M) f
      (𝓝 (scatter g η J a₀ P L ht hr hp d U hc M)) := by
  unfold scatter
  refine tendsto_finsetSum _ fun V _ => ?_
  by_cases h : Vacancy m M w V
  · simp only [pieces,dite_eq_left h]
    exact row_limit g η J a₀ P L ht hr hp d U M hc h hd' hP'
  simp only [pieces,dite_eq_right h]
  exact tendsto_const_nhds

include hd' hP' in
theorem cross_limit (h : Register.Cluster m H D) :
    Tendsto (fun j => Raise.cross g η J a₀ (P' j) L ht hr hp (d' j) U h) f
      (𝓝 (Raise.cross g η J a₀ P L ht hr hp d U h)) := by
  unfold Raise.cross
  refine apply_limit univ _ ?_ ?_
  · exact fun z i a => hP' i.val (Raise.word h.1 a₀ z i.val) a
  exact fun z => tendsto_fixed_raw g η h.1 ht (child_free J _ _) hr hp
    (child_cover J _ _) d U hd' (Finset.Subset.refl _) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
