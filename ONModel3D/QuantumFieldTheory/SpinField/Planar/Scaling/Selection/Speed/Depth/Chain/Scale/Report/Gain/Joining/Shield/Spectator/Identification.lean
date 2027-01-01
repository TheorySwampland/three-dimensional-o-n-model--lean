module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Close
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Actual

/-! The same microscopic program converges at each legal tuned graph to the printed table. All inverse rows and ordinary words use the same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Equator.Rigid (axialUnit normalizedKernel Growth)
open Cut (Atom label)
open scoped Topology Classical
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable {w : Multiset (Atom s)} {hν : IsFreeBoundaryState betaChi ν}
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

open Mark.Book (key)
variable {κ : Type} [Fintype κ] {F : Frame κ}
    {b : Book κ} {D : Module.End ℝ (κ → ℝ)}

open Network.Eliminate (low)
open Cut.Lattice (wall Covered)
variable {d M C E : ℝ} [FiniteDimensional ℝ (low Q b.base d)]
    {e : OrthonormalBasis κ ℝ (low Q b.base d)}

local notation "leftEnd" => Short.inner hν R b.unit b.base b.left
local notation "rightEnd" => Short.outer hν R b.unit b.base b.right

def CoveredWalls (b : Book κ) (R : Spacing) (B : ℕ) (T : ℝ) (x : Data s) :=
  ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R b.left (wall R T B x i j)

def Charged (hν : IsFreeBoundaryState betaChi ν) (b : Book κ)
    [FiniteDimensional ℝ (low Q b.base d)] (e : OrthonormalBasis κ ℝ (low Q b.base d))
    (R : Spacing) (B : ℕ) (M C E T : ℝ) (x : Data s) :=
  ∀ i : Chain s, ∀ j < s.2.2 i+1, let r := wall R T B x i j
    Height.Effective e ν M C E B r (Short.inner hν R b.unit b.base b.left r)
      (Short.outer hν R b.unit b.base b.right r)

theorem identification (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing (fun j => spacing (t j)))
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q b.base) (hL : Mark.Agrees L (normalizedKernel Q) b.base)
    (hQ : Mobius.Table.Symmetric (normalizedKernel Q))
    (he : F.ends = b.ends) (hd : ∀ y, gram F L (D y) = y) (hc : Similar L)
    (hF : Fit F) (hB : F.ratio.val = (B:ℝ)) {X : Family → ℝ} (hX : b.Printed L D F X)
    {w : Family} (hw : Legal F.protect F.ratio.val w.2) (ht : F.Tuned w)
    (hf : ∀ᶠ n in atTop, Tree.Fits R (t n) F.protect B (Mark.Tree.data w))
    (ho : ∀ᶠ n in atTop, CoveredWalls b R B (t n) (Mark.Tree.data w))
    (hm : ∀ᶠ n in atTop, Charged hν b e R B M C E (t n) (Mark.Tree.data w)) :
    Tendsto (fun n => Tree.read hν e leftEnd rightEnd R (t n) F.protect B (Mark.Tree.data w))
      atTop (𝓝 (X w)) := by
  let y := Mark.Tree.data w
  let u := fun n => Short.raw hν b.unit R (t n) B y
  let v := fun n => Short.inverseAt hν b.unit e b.left b.right R (t n) B y
  have hu : Consequent b L F.ratio y u := by
    have hr : F.ratio = (⟨B, hB ▸ F.ratio.property⟩ : Spacing) := Subtype.ext hB
    rw [hr]
    exact fun _ _ hε hy => raw_tendsto hν hS hp ha hl hs hL hQ hf (hB ▸ F.ratio.property) b.unit hε hy
  refine (close_limit he hd hc hF hX hw ht hu (v := v) ?_).congr' ?_
  · intro i j hj
    filter_upwards [ho,hm] with n h₁ h₂
    exact (Short.paid hν b.unit e b.left b.right i j (h₁ i j hj) (h₂ i j hj)).1
  filter_upwards [hf,ho] with n hn hg
  rw [← Short.actual_eq hν b.unit e b.left b.right hn hg]
  have heq : Sum.elim (u n) (v n) = Cut.Lattice.factors ν
      (Short.field hν R b.unit (t n) B y) (v n) := by
    funext z
    cases z <;> rfl
  rw [heq,Mark.Book.code,hB]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
