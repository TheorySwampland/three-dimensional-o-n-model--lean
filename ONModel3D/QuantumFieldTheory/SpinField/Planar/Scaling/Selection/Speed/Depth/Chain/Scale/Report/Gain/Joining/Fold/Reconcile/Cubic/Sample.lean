module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Join

/-! An arbitrary ordering gives the same measured series. A signed cube
motion multiplies the coefficients by exactly the product of the mark signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Finset Filter Reference PowerSeries
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Compatible)
open Survey (Index shell sites thickness)
open Expense (Same)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {U : ℤ → Expansion ℕ A X}
    {s j k m n G : ℕ} {K : Channel (width m) A} {μ : Fin 2 → A → ℝ}
    {w w' : List Signal.Mark} {g : Filter ℕ} {T : ℕ → ℕ}

def Fits (m G j n : ℕ) (w : List Signal.Mark) : Prop :=
  ∀ u ∈ w, width m * (G * thickness 4 j) ≤ u.2.1 ∧ ‖u.1‖ + 2*u.2.1 ≤ (n:ℝ)

theorem Fits.moved (h : Fits m G j n w) (a : Group3) :
    Fits m G j n (w.map (turnMark a)) := by
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  simpa only [turnMark,site_norm] using h z hz

omit [Nonempty A] in
theorem Fits.sites (h : Fits m G j n w) (hc : Meet.Mixing.Interior K)
    (hb : 1 < width m) (hg : 0 < G) :
    Survey.sites K (shell m G (thickness 4 j)) w ⊆ box n := by
  intro z hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  obtain ⟨hd,hu⟩ := h _ (List.get_mem w i)
  exact mem_box_norm.mpr ((Survey.support_width hc hb hg
    (pow_pos (Nat.zero_lt_one.trans_le (le_max_left 1 j)) 4) hd hi).trans hu)

local notation "P" => Profile.sample (fun i => Survey.panel K (shell m G (thickness 4 i)) μ) U

variable (hc : Meet.Mixing.Interior K) (hk : Compatible β K) (hμ : Colored β μ)
include hc hk hμ

set_option maxHeartbeats 1300000 in
theorem permuted (h : w.Perm w') : P s j w = P s j w' := by
  obtain ⟨p⟩ := order_of_perm h
  funext x
  ext d
  have ht : Transport β 1 U s j d (sites K (shell m G (thickness 4 j)) w)
      (sites K (shell m G (thickness 4 j)) w') := Transport.equal (sites_of_perm K _ h)
  have he := Matching.series (p := p) (G := G) (H := thickness 4 j)
    (hc := hc) (hk := hk) (hμ := hμ) (h := ht) x d le_rfl
  rw [sign_one,map_one,one_mul] at he
  exact he.symm

set_option maxHeartbeats 1300000 in
theorem rotated (hb : 1 < width m) (hg : 0 < G) (hu : TreeJet.Consistent U s (-(j:ℤ)))
    (ht : Whole β U s j n k) (h : Fits m G j n w) (a : Group3) (x : X) :
    Same k (P s j (w.map (turnMark a)) x) (C (sign a w) * P s j w x) :=
  Matching.series (p := Matching.mapped a w) (G := G) (H := thickness 4 j)
    (hc := hc) (hk := hk) (hμ := hμ) (h := ht.transport hu a (h.sites hc hb hg)
      ((h.moved a).sites hc hb hg)) x

theorem Retained.sample (hb : 1 < width m) (hg : 0 < G)
    (hr : Retained g T β U) (k B : ℕ) :
    ∀ᶠ s in g, ∀ j ∈ Icc 1 (T s), ∀ w, Fits m G j (Probe.size B j) w →
    ∀ a : Group3, ∀ x, ∀ d ≤ k,
      coeff d (P s j (w.map (turnMark a)) x) = sign a w * coeff d (P s j w x) := by
  filter_upwards [hr.whole k B] with s hs j hj w hw a x d hd
  rw [rotated hc hk hμ hb hg (hr.consistent s _) (hs j hj) hw a x d hd,coeff_C_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
