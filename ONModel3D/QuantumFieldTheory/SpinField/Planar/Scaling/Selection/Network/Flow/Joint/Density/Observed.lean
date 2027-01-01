module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Tail

/-! The observed vacuum column and the actual swing are measured on one exterior series. -/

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

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)


open Annulus (outputRow outerSum socket)

local notation "Z₁" => Mark.moment L
local notation "f₀" => (Mark.moment L ∘ F.lowWord)
local notation "v₀" => outputRow F (f₀)
local notation "y₀" => outputRow F (outerSum F N I)
local notation "t₀" => outputRow F (A₀ (F.tail N s.density rfl))
local notation "P₁" => P₀ (F.propagator s.ladder rfl (F.flat o) rfl)
local notation "K₁" => Block.full D M π u x
  (Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ : Fin 1 => N.vacuum) s.empty)
local notation "B₁" => Block.right (F.hollowed o) D M π u x
local notation "N₁" => Block.lower J (fun _ : Fin 1 => N.vacuum)

def observed (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ) (π : Reading (Separated.Quotient D M) J)
    (o : F.Tables) (t : Hulled) (i : κ) : J :=
  ∑ k, F.ends.left i k • π (read o u x D M (F.crest o k true) t)

local notation "C₀" => observed u x D M π o

include a

omit [Nonempty κ] in
theorem observed_series (t : Hulled) (i : κ) :
    Sums (fun n => Annulus.crown F (Y₀) t n i) (C₀ t i) := by
  exact Sums.weighted
    (a := fun k n => Y₀ (join t.1 (F.crown k (t,n))))
    (b := fun k => π (read o u x D M (F.crest o k true) t))
    (fun k => crown D M π a.analytic a.base a.ample a.fit t.1 t.2 k)
    (F.ends.left i)

omit [Nonempty κ] in
theorem observed_empty (t : Hulled) (k : Fin F.ends.count) :
    π (read o u x D M (F.crest o k true) (vacant,t.2)) =
      π (read o u x D M (F.crest o k false) t) := by
  have hu : Sums (fun n => Y₀ (join vacant (F.crown k ((vacant,t.2),n))))
      (π (read o u x D M (F.crest o k true) (vacant,t.2))) :=
    crown D M π a.analytic a.base a.ample a.fit vacant t.2 k
  have hv : Sums (fun n => Y₀ (F.crown k (t,n))) (π (read o u x D M (F.crest o k false) t)) :=
    naked D M π a.analytic a.base a.ample a.fit t.1 t.2 k
  exact (hu.congr (b := fun n => Y₀ (F.crown k (t,n))) fun n => by
    rw [Annulus.vacant_join]; rfl).unique hv

omit [Nonempty κ] in
theorem empty_column (i : κ) (j : Fin 1) :
    B₁ i j = C₀ (vacant,Frame.unit) i := by
  rw [Block.right,Matrix.of_apply,hollowed D M π a.analytic a.base a.paid,observed]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (F.ends.left i k • ·) (a.observed_empty (vacant,Frame.unit) k).symm

omit [Nonempty κ] in
theorem observed_swing (t : Hulled) :
    (fun i => ∑ k, F.ends.left i k • π (read o u x D M (F.swing o k) t)) =
      C₀ t - Y₀ t.1 • C₀ (vacant,t.2) := by
  funext i
  rw [Pi.sub_apply,Pi.smul_apply,observed,observed,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [a.observed_empty t,swing D M π a.analytic a.base a.ample t.1 t.2 k,smul_sub,
    mul_smul_comm]

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
