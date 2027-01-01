module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Old

/-! The full linear family transforms by the signed affine action on every output support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Meet.Terminal (rule)
open Symmetry (Fixed move move_based letter_apply)
open Symmetry.Cube (action)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q : ℝ}
    {η : Wide} {m n : ℕ} {β : Group3 →* Equiv.Perm A}
    (l : Length F u r δ) {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} {y : Solution b h o U hc J C}
    {p : Law A} {d : Entries A F (r*(1/2+δ)) r}
    {P : Site → Word A m → Law A}
open Stress.Fixed.Construction.Mesh.Root (embed)
open Precision.Raise (child_free child_cover)
variable (s : Cluster.Scheme F u r H δ m n)
    (hd : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U)
    (hp : ∀ k a, p.mass (β k a) = p.mass a)
    (hk : Natural β t (fun _ => rule hc 0)) (g : Group3) (z i : Site) (pad : A)
variable {x : Bundle.Pair F u r}

include hd hp hv hk in
theorem line (hx : Background η q x) (hy : Selected β y) :
    Uniform β η (linear s l y p d pad x q) := by
  intro g z X Y h c c' hcc
  by_cases hs : X.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    rw [image_singleton] at h
    subst Y
    rw [linear_single,linear_single]
    have he := hcc ⟨i,mem_singleton_self _⟩ ⟨travel g z i,mem_singleton_self _⟩ rfl
    change Twin η g _ (row s l y p d i pad x q (c ⟨i,mem_singleton_self _⟩))
      (row s l y p d (travel g z i) pad x q (c' ⟨travel g z i,mem_singleton_self _⟩))
    rw [he,row,row,Pi.add_apply,Pi.add_apply]
    exact (response l hd hp g z i hy _).add (restored l s hd hv hp hk g z i pad hx _)
  have hY : Y.card ≠ 1 := by rw [← h,card_image_of_injective _ (travel g z).injective]; exact hs
  rw [linear_zero _ _ _ _ _ _ _ hs,linear_zero _ _ _ _ _ _ _ hY]
  exact Affine.zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
