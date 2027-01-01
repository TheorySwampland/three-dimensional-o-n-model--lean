module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Correct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Pith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Gauged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Stress

/-! A single measured chart, insertion and printed word law for the two physical systems. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ
open Letter.Period.Magnetic.Print (Character)
open Mark (Book Similar Center Dilates moment)
open scoped Matrix Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    {D : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {T : Fin r → J}
    {s : F.Solvable τ N r o V} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {d : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Family → Point 2 → J} {m : J}

local notation "Y₀" => word D M π o u x
local notation "P₀" => matrixRead D M π u x
local notation "A₀" => result D M π T u x
local notation "D₀" => Matrix.of (Book.entry d)
local notation "q₀" => χ F.ratio.val
local notation "e₀" => χ ((F.period^N.soft)⁻¹)
local notation "W₀" => Wall.pointColumn F L (e₀)
local notation "H₀" => F.halo N s.motor.density s.motor.density_weight s.motor.zeroth s.motor.zeroth_weight
local notation "X₀" => endpoints D M π s.motor u x
local notation "U₀" => π ∘ read o u x D M (F.husks N s.motor.zeroth s.motor.zeroth_weight)
local notation "R₀" => fun t => sumOf (Annulus.near F N (moment L) I (e₀) m t)

structure Actual (s : F.Solvable τ N r o V) (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J) (b : Book κ)
    (L : Mark.Space J →ₗ[J] J) (d : Module.End J (κ → J))
    (χ : ℝ → J) (I : Family → Point 2 → J) : Prop where
  analytic : AnalyticAt ℝ x 0
  base : x 0 = F.slice o u.width
  fit : Fit F
  placement : Slot.Placement F (1/3)
  ample : Room.Ample F N F.bound
  paid : F.Paid N F.bound
  ends : F.ends = b.ends
  character : Character χ
  gauged : Gauged x D M π χ s.steady u
  similar : Similar L
  centered : ∀ τ : Critical.Spacing, Center L τ (χ τ.val⁻¹)
  scaled : ∃ a, Dilates (moment L) F.ratio a
  printed : b.Printed L d F (word D M π o u x)
  dual : matrixRead D M π u x s.twin = Matrix.of (Book.entry d)
  sound : ∀ {a : Family × Sphere}, Room.SoundAt F N F.bound a →
    atPlace u x D M π T s.density a = lifted I a.1 a.2
  vacuum : ∀ {w : Family}, Room.Proper F w → w.1 = 0 →
    ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → lifted I w g = 0

def ContactData (F : Frame κ) (N : Tuning κ) (L : Mark.Space J →ₗ[J] J)
    (Z : Family → J) (I : Family → Point 2 → J)
    (q e m : J) (d : Module.End J (κ → J)) : Prop :=
  ∀ O g, Room.ClearAt F O g → Plain O → ∀ c,
    Annulus.Contact F N (moment L) Z I q e m (Matrix.of (Book.entry d)) (O,g,c) ∧
    ∀ μ : Module.Dual ℝ J, Summable fun n => μ (Annulus.near F N (moment L) I e m (O,g,c) n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
