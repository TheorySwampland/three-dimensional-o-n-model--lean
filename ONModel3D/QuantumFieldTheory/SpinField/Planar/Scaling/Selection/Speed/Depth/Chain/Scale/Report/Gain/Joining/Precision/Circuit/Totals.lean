module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Records

/-! The price-restored unmarked packet and every labelled output converge in the full narrow norm. -/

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


include hx' in
theorem part_limit (q : ℝ) :
    Tendsto (fun j => part g η q (x' j) hc rfl) f (𝓝 (part g η q x hc rfl)) := by
  have he : Tendsto (fun j (_ : Fin D.card) => x' j) f (𝓝 (fun _ => x)) :=
    tendsto_pi_nhds.mpr fun _ => hx'
  exact ((Draw.group g η hc.1 w q).cont.tendsto _).comp he

include hd' hx' hP' in
theorem joined_limit (q : ℝ) :
    Tendsto (fun j => joined g η J a₀ (P' j) L ht hr hp (d' j) U hc M q (x' j)
      (p (output m w))) f
      (𝓝 (joined g η J a₀ P L ht hr hp d U hc M q x (p (output m w)))) :=
  restore_limit _ (scatter_limit g η J a₀ P L ht hr hp d U M hc hd' hP')
    (part_limit g η hc x hx' q)

include hd' hx' hP' in
theorem value_limit (q : ℝ) (e : Marked) :
    Tendsto (fun j => value g η J a₀ (P' j) L ht hr hp (d' j) U M (x' j) p q Y e) f
      (𝓝 (value g η J a₀ P L ht hr hp d U M x p q Y e)) := by
  by_cases h : Draw.Cluster m H e.2 ∧ output m e.2 = Y
  · simp only [value,dite_eq_left h]
    by_cases hs : size e.1 = 1
    · simp only [dite_eq_left hs,original_change]
      have he := original h.1 hs h.2
      cases he
      exact cross_limit g η J a₀ P L ht hr hp d U hd' hP' (original_cluster h.1 hs)
    simp only [dite_eq_right hs]
    obtain ⟨hc,rfl⟩ := h
    exact joined_limit g η J a₀ P L ht hr hp d U M hc x p hd' hx' hP' q
  simp only [value,dite_eq_right h]
  exact tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
