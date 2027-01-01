module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Recurrence

/-! The one-step adjoint equation preserves the symmetry of a signed row, including every lower-order forcing term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity

open Finset PowerSeries Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Meet.Taylor (table kernel)
open Reverse (Test)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n s : ℕ} {K : Channel (width m) A} {q z : Letters A} {β : Group3 →* Equiv.Perm A}
    {H : Update.Layers A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}
    {F : Reverse.Row A s}

def Fixed (β : Group3 →* Equiv.Perm A) (F : Reverse.Row A s) : Prop :=
  ∀ a : Group3, ∀ f : Test A s, F (f ∘ carryWord β a s) = F f

section

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Fixed.zero : Fixed β (0 : Reverse.Row A s) := fun _ _ => rfl

theorem Fixed.add {G : Reverse.Row A s} (h : Fixed β F) (g : Fixed β G) : Fixed β (F+G) := by
  intro a f
  rw [LinearMap.add_apply,h a f,g a f,LinearMap.add_apply]

theorem Fixed.smul (h : Fixed β F) (c : ℝ) : Fixed β (c • F) := by
  intro a f
  rw [LinearMap.smul_apply,h a f,LinearMap.smul_apply]

theorem Fixed.sum {ι : Type} {I : Finset ι} {v : ι → Reverse.Row A s}
    (h : ∀ i ∈ I, Fixed β (v i)) : Fixed β (∑ i ∈ I, v i) := by
  intro a f
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  exact sum_congr rfl fun i hi => h i hi a f

end

omit [Nonempty A] in
theorem average (h : Symmetric β q) (hq : ∀ S x, 0 < entries q S x) (s : ℕ) :
    Fixed β (Update.average hq s) := by
  intro a f
  rw [Update.average_apply,Update.average_apply,Law.mean,Law.mean]
  refine Fintype.sum_equiv (carryWord β a s) _ _ fun y => ?_
  change entries q (box s) y * f _ = entries q (box s) _ * f _
  rw [h.mass]

theorem Fixed.reading (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hK : Respects β K) (hs : Symmetric β q) (h : Update.Invariant β H)
    (hf : Fixed β F) (d : ℕ) :
    Fixed β (Update.Dual.reading hc hq d H F) := by
  intro a f
  rw [Update.Dual.reading_apply,posterior hc hq hK hs h s d a f,hf]
  rfl

theorem update (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (hK : Respects β K)
    (hs : Symmetric β q) (ht : Symmetric β z) {v : Update.Power.Pair A s}
    (h : Update.Invariant β v.1) (hf : Fixed β v.2) (d : ℕ) :
    Fixed β (Update.Power.update hc hq hz s d v).2 :=
  (hf.reading hc hq hK hs h d).add ((average ht hz s).reading hc hq hK hs h (d+1))

open Meet.Reading (positive)
open Jet (point layers source term curve)
variable {p : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y : Jet.Field p) (G : Jet.Law A s) (j : ℕ)
    (hK : Respects β K) (hs : Symmetric β (p j)) (ht : Symmetric β (p (j+1)))

include hK hs ht in
theorem forcing (hy : ∀ i < n, Update.Invariant β (layers hκ hp Y i j))
    (hg : ∀ i < n, Fixed β (G i (j+1))) :
    Fixed β (source hc hκ hp Y G n j).2 := by
  rw [source,Prod.snd_sum]
  refine Fixed.sum fun d _ => ?_
  rw [term,Update.Power.extract,Prod.snd_sum]
  refine Fixed.sum fun i _ => ?_
  rw [Prod.smul_snd]
  apply Fixed.smul
  refine update hc _ _ hK hs ht ?_ ?_ _
  · rw [curve,Prod.fst_sum]
    refine Jet.symmetric_sum fun t _ => ?_
    rw [Prod.smul_fst]
    exact Jet.symmetric_scale (hy t.val t.isLt) _
  rw [curve,Prod.snd_sum]
  refine Fixed.sum fun t _ => ?_
  rw [Prod.smul_snd]
  exact (hg t.val t.isLt).smul _

include hK hs in
theorem Fixed.predict (h : Update.Invariant β H) (hf : Fixed β F) :
    Fixed β (F.comp (Reverse.predict hc hκ hp s j)) := by
  have he : F.comp (Reverse.predict hc hκ hp s j) =
      Update.Dual.reading hc (positive (hp j) hκ) 0 H F := by
    apply LinearMap.ext
    intro f
    rw [Update.Dual.reading_apply,Update.posterior_zero]
    rfl
  rw [he]
  exact hf.reading hc _ hK hs h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity
end
