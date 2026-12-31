module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Local

/-! A common set of raw pins inside the exchanged region is enough.
Pins on its exterior need not match except on the immediate collar.
Consequently the product of the true spin densities is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {D F : Evidence W} {w v : Weight Λ W}
    {x y : Pattern 2 Λ × W}

open NonGaussian
namespace Exchange

variable {S : Finset Site} {k : W × W → W × W} {hk : Function.Involutive k}

structure Aligned (D F : Evidence W) (x y : Draw Λ W) (S : Finset Site) : Prop where
  pins : ∀ i : ↥Λ, i.val ∈ S → (i.val ∈ D.pins ↔ i.val ∈ F.pins)
  fixed : ∀ i : ↥Λ, i.val ∈ S → i.val ∈ D.pins → x.1 i = y.1 i

structure Collar (D F : Evidence W) (x y : Draw Λ W) (S : Finset Site) : Prop where
  inside : neighborhood S ⊆ Λ
  boundary : ∀ i : ↥Λ, i.val ∈ neighborhood S → i.val ∉ S →
    i.val ∈ D.pins ∧ i.val ∈ F.pins ∧ x.1 i = y.1 i

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Aligned.flip (h : Aligned D F x y S) : Aligned F D y x S :=
  ⟨fun i hi => (h.pins i hi).symm,fun i hi hv => (h.fixed i hi ((h.pins i hi).mpr hv)).symm⟩

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Aligned.first (h : Aligned D F x y S) (u v : Draw Λ W) :
    (pin D.pins x (pin (Λ \ S) u v)).1 =
    (pin (Λ \ S) (pin D.pins x u) (pin F.pins y v)).1 := by
  funext i
  by_cases hs : i.val ∈ S
  · by_cases hi : i.val ∈ D.pins
    · simp [pin,hs,hi,(h.pins i hs).mp hi,h.fixed i hs hi]
    have hn := mt (h.pins i hs).mpr hi
    simp [pin,hs,hi,hn]
  simp [pin,hs]

def applyPins (D F : Evidence W) (x y : Draw Λ W) (p : Draw Λ W × Draw Λ W) :=
  (pin D.pins x p.1,pin F.pins y p.2)

theorem Aligned.commute (h : Aligned D F x y S) (p : Draw Λ W × Draw Λ W) :
    applyPins D F x y ((region S k hk).turn p) =
      (region S k hk).turn (applyPins D F x y p) :=
  Prod.ext (Prod.ext (h.first p.1 p.2) rfl) (Prod.ext (h.flip.first p.2 p.1) rfl)

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Collar.agree (h : Collar D F x y S) {u v : Draw Λ W} (hu : D.same x u)
    (hv : F.same y v) : AgreesOn (neighborhood S) u.1 (pin (Λ \ S) v u).1 := by
  intro i hi
  by_cases hs : i.val ∈ S
  · simp [pin,hs]
  obtain ⟨hd,hf,he⟩ := h.boundary i hi hs
  simp [pin,hs,← hu.1 i hd,← hv.1 i hf,he]

omit [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W] in
theorem Collar.flip (h : Collar D F x y S) : Collar F D y x S := by
  refine ⟨h.inside,fun i hi he => ?_⟩
  obtain ⟨a,b,c⟩ := h.boundary i hi he
  exact ⟨b,a,c.symm⟩

theorem Collar.preserve (h : Collar D F x y S)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {u v : Draw Λ W} (hu : D.same x u) (hv : F.same y v) :
    let p := (region S k hk).turn (u,v)
    windowDensity 2 Λ (betaChi,ν) p.1.1 * windowDensity 2 Λ (betaChi,ν) p.2.1 =
      windowDensity 2 Λ (betaChi,ν) u.1 * windowDensity 2 Λ (betaChi,ν) v.1 := by
  have he (u v : Draw Λ W) : AgreesOn (Λ \ S) u.1 (pin (Λ \ S) u v).1 := by
    intro i hi
    exact (ite_eq_left hi).symm
  exact (Raw.swap hν h.inside (he u v) (he v u) (h.agree hu hv) (h.flip.agree hv hu)).symm

variable {A : Type} {a : Draw Λ W → A}

def Swaps (t : Exchange Λ W) (w v : Weight Λ W) (D F : Evidence W)
    (x y : Draw Λ W) (a : Draw Λ W → A) : Prop :=
  ∀ u z, D.same x u → F.same y z →
    let q := t.turn (u,z)
    D.same x q.1 ∧ F.same y q.2 ∧
      w.value q.1 * v.value q.2 = w.value u * v.value z ∧ a q.1 = a z

theorem Swaps.trade (hs : (region S k hk).Swaps w v D F x y a)
    (ha : Aligned D F x y S) : (region S k hk).Trades w v D F x y a := by
  intro p hp
  have hu : D.same x (pin D.pins x p.1) := Evidence.holds hp.1
  have hv : F.same y (pin F.pins y p.2) := Evidence.holds hp.2
  have ht := hs _ _ hu hv
  change D.same x ((region S k hk).turn (applyPins D F x y p)).1 ∧
    F.same y ((region S k hk).turn (applyPins D F x y p)).2 ∧
    w.value ((region S k hk).turn (applyPins D F x y p)).1 *
      v.value ((region S k hk).turn (applyPins D F x y p)).2 = _ ∧
    a ((region S k hk).turn (applyPins D F x y p)).1 = _ at ht
  rw [← ha.commute] at ht
  exact ⟨⟨ht.1.2,ht.2.1.2⟩,ht.2.2⟩

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
