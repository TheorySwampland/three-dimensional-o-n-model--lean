module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region

/-! The same integration statement covers the empty family.
The scalar density on the marked sphere includes its volume factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ

variable {κ J P : Type} [CommRing J] [Algebra ℝ J] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)
    (π : Reading (Separated.Quotient D M) J) (T : Fin r → J)
    (E : F.Quantity o (Frame.Place r)) (he : E.weight = F.placed r)
    {N : Tuning κ} (σ : P → Family) (hσ : Measurable σ)
    (Z : Set (P × Point 2)) (hZ : MeasurableSet Z)
    (A : P → ℝ) (hA : Measurable A) (ha : ∀ p, 0 < A p) (c : Weight P)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (p : P)

local notation "Y₀" => Set.preimage (Prod.mk p) Z
local notation "R₀" => Separated.Quotient D M

open Flow.Room (Region Terminal SoundAt focus around_power)

theorem vacant_eq {w : Family} (h : w.1 = 0) : w = vacant := by
  rcases w with ⟨m,w⟩
  change m = 0 at h
  subst m
  exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)

omit [Algebra ℝ J] in
theorem empty_target {H : Family → Sphere → J} {R : Family → J}
    (ha : Flow.Room.Ample F N F.bound) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (h : ∀ {a : Family × Sphere}, Terminal F F.bound a → H a.1 a.2 = R (focus a.2 a.1))
    (hv : R vacant = 0)
    {w : Family} (hw : Flow.Room.Proper F w) (h₀ : w.1 = 0)
    (g : Sphere) (hg : ∃ l : ℤ, g.2.val = F.period^l) : H w g = 0 := by
  have hc : Flow.Room.ClearAt F w g := by
    refine ⟨hw.legal,hw.tuned,hg,fun i => ?_⟩
    exact (Nat.ne_of_gt (Fin.pos i) h₀).elim
  have he : focus g w = vacant := vacant_eq h₀
  exact (h (ha.terminal hf hp hc)).trans ((congrArg R he).trans hv)

include hx h₀ in
set_option maxHeartbeats 1200000 in
theorem region {H : Family → Sphere → J} {v : Family}
    (hc : c.amp p = F.diagram.amp v) (hs : c.size p = F.diagram.size v)
    (hr : Region F N F.bound (σ p) v (Y₀) (A p))
    (h : ∀ {a : Family × Sphere}, SoundAt F N F.bound a → atPlace u x D M π T E a = H a.1 a.2)
    (hz : ∀ {w : Family}, Flow.Room.Proper F w → w.1 = 0 →
      ∀ g : Sphere, (∃ l : ℤ, g.2.val = F.period^l) → H w g = 0) (μ : Dual ℝ J) :
    let g := F.around N.fine (σ p)
    let U (y) := ((g y).2.val^3)⁻¹ * μ (H (σ p) (g y))
    IntegrableOn U (Y₀) ∧
    μ (row (R := R₀) π T
        (fun i => read o u x D M (F.denseAt E he N.fine σ hσ Z hZ A hA ha c) (p,i))) =
      ∫ y in Y₀, U y := by
  intro g U
  have hd (y) (hy : y ∈ Y₀) : atPlace u x D M π T E (σ p,g y) = H (σ p) (g y) :=
    h (hr.sound y hy)
  by_cases hw : (σ p).1 = 0
  · have h₁ (y) : H (σ p) (g y) = 0 := hz hr.proper hw _ (around_power F N.fine _ _)
    have h₂ : U = fun _ => 0 := by funext y; simp only [U,h₁,map_zero,mul_zero]
    have h₃ := shell_zero D M π T E he N.fine σ hσ Z hZ A hA ha c hx h₀ p
      (fun y hy => (hd y hy).trans (h₁ y))
    rw [h₂,h₃,map_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,rfl⟩
  have hf (i : Fin r) : Fair volume (F.grain N.fine σ Z)
      (fun q => A q.1) F.bound (p,i) :=
    (hr.mass hw).fair (σ := σ) (Z := Z) (p := p) (f := A) i
  refine shell D M π T E he N.fine σ hσ Z hZ A hA ha c hx h₀ p hf
    (H := fun y => H (σ p) (g y)) hd (fun y hy => Or.inl ?_) μ
  rw [ChargedAt,hc,hs]
  exact hr.price hw y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
