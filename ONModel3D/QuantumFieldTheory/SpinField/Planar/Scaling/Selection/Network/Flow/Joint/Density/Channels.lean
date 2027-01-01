module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Kernel

/-! Combine the insertion recurrence with the true contact system at every reference sample. -/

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

def IsSample (s : F.Solvable τ N r o V) (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (L : Mark.Space J →ₗ[J] J) (d : Module.End J (κ → J))
    (χ : ℝ → J) (I : Family → Point 2 → J) (m : J) (t : Rooted) : Prop :=
  Annulus.Sample F N (moment L) (word D M π o u x) I
    (χ F.ratio.val) (χ (F.finer N.soft).val) m (Matrix.of (Book.entry d))
    (endpoints D M π s.motor u x)
    (result D M π T u x (F.halo N s.motor.density s.motor.density_weight
      s.motor.zeroth s.motor.zeroth_weight))
    (π ∘ read o u x D M (F.husks N s.motor.zeroth s.motor.zeroth_weight))
    (fun t => sumOf (Annulus.near F N (moment L) I (χ (F.finer N.soft).val) m t))
    (Wall.pointColumn F L (χ (F.finer N.soft).val)) t

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)

include a

variable [FiniteDimensional ℝ J]
    (g : ContactData F N L (word D M π o u x) I (χ F.ratio.val) (χ (F.finer N.soft).val) m d)

include g in
set_option maxHeartbeats 1300000 in
theorem sample {O : Family} {w : Sphere} (hc : Room.ClearAt F O w) (hp : Plain O) (c : Fin 2) :
    IsSample s u x D M π T L d χ I m (O,w,c) := by
  unfold IsSample
  have h₁ := a.gauged.first (s := s) a.analytic a.base a.paid
  have h₂ := a.gauged.zeroth (s := s) a.analytic a.base a.paid
  have hh := husk_sum D M π a.analytic a.base a.ample s.motor h₂ (O,w,c)
  obtain ⟨hC,hS⟩ := g O w hc hp c
  refine ⟨edge_sum D M π a.analytic a.base a.ample a.fit s.motor h₁ (O,w,c),hh,?_,
    ?_,sumOf_spec hS,hC⟩
  · intro n
    have hd (v : κ → J) : d v = Matrix.of (Book.entry d) *ᵥ v :=
      funext fun i => Book.apply_entry d v i
    have he := Wall.point a.fit a.similar a.character a.centered a.ends a.placement a.printed
      a.ample hc hp c n
    simp only [hd] at he
    exact he
  have hv := halo D M π T s.density rfl a.analytic a.base a.sound a.vacuum a.ample
    a.fit a.placement s.motor.zeroth s.motor.zeroth_weight hc c
  rw [funext h₂] at hv
  exact Annulus.masked_sum hv (a.character.unit F.ratio.property) hh

include g in
theorem samples (c : Fin 2) (k : Fin F.ends.count) :
    IsSample s u x D M π T L d χ I m (F.sample N k c) :=
  a.sample g (a.ample.margins.sample a.fit a.placement k c) (Pattern.plain _ _ _) c

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
