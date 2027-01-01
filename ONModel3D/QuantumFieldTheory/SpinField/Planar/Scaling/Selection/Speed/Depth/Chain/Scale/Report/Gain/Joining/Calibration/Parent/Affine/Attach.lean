module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Attach

/-! Test each coordinate of the actual gluing map to compare signed products. -/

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

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Cluster (Scheme)
open Precision.Raise (active idle)

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
    (s : Scheme F u r H δ m n)
local notation "v" => r*(1/2+δ)
open Precision.Raise (mix)

theorem scaled_test {Ω : Type} [MeasurableSpace Ω] {L : N Ω →L[ℝ] ℝ}
    (ht : Tested L) (c : ℝ) : Tested (c • L) := by
  obtain ⟨t,he⟩ := ht
  exact ⟨c • t,fun w => by rw [_root_.smul_apply,he,map_smul]⟩

theorem Twin.product {w w' : ℝ}
    {x : Space F w r X} {x' : Space F w r X'}
    {y : Space F w' r B} {y' : Space F w' r B'} {a : QFTInfra.Foundation.Point 2}
    (h : Twin η g a x x') (h' : Twin η g a y y')
    {T : N (Fiber F w r X × Fiber F w' r B) →L[ℝ] ℝ}
    {U : N (Fiber F w r X' × Fiber F w' r B') →L[ℝ] ℝ}
    (h₁ : Tested T) (h₂ : Tested U)
    (hp : ∀ (i : Fiber F w r X) (j : Fiber F w r X'), (nodes i.val).image (image g a) = nodes j.val →
      ∀ (k : Fiber F w' r B) (l : Fiber F w' r B'), (nodes k.val).image (image g a) = nodes l.val →
        T (N.product (Support.point η i) (Support.point η k)) =
          polarity g.2 k.val * (polarity g.2 i.val *
            U (N.product (Support.point η j) (Support.point η l)))) :
    T (N.product x y) = U (N.product x' y') := by
  refine h (T.comp ((N.product (Ω := Fiber F w r X) (Λ := Fiber F w' r B)).flip y))
    (U.comp ((N.product (Ω := Fiber F w r X') (Λ := Fiber F w' r B')).flip y'))
    (tested_left h₁ y) (tested_left h₂ y') ?_
  intro i j hij
  exact h' (T.comp (N.product (Support.point η i)))
    (polarity g.2 i.val • U.comp (N.product (Support.point η j)))
    (tested_right h₁ _) (scaled_test (tested_right h₂ _) _) (hp i j hij)

theorem glue (ht : 1/2+δ+u ≤ 1) (hd : Disjoint X B) (he : Disjoint X' B')
    {x : Space F (v) r X} {x' : Space F (v) r X'} {y : Space F (r*u) r B}
    {y' : Space F (r*u) r B'} {a : QFTInfra.Foundation.Point 2}
    (h : Twin η g a x x') (h' : Twin η g a y y') :
    Twin η g a (Precision.Raise.attach s η ht hd (N.product x y))
      (Precision.Raise.attach s η ht he (N.product x' y')) := by
  intro L R hl hr hp
  refine h.product h' (tested_attach s η ht hd hl) (tested_attach s η ht he hr) ?_
  intro i j hij k l hkl
  simp only [ContinuousLinearMap.comp_apply]
  rw [attach_point s η ht hd i k,attach_point s η ht he j l]
  have hh := hp (mix s ht hd (i,k)) (mix s ht he (j,l)) (by
    change (nodes (Flow.join i.val k.val)).image _ = nodes (Flow.join j.val l.val)
    rw [Mark.Tree.nodes_join,Mark.Tree.nodes_join,image_union,hij,hkl])
  rw [hh]
  change polarity g.2 (Flow.join i.val k.val) * _ = _
  rw [Letter.Period.Magnetic.Recovery.Full.polarity_join,mul_comm (polarity g.2 i.val),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
