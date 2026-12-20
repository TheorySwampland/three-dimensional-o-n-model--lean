module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Angular
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Projection
public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Relabel
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Readout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit

/-! Read a shifted finite section using the record and the two remaining
angles. All identities include vanishing radii, os/vector/bridge.md,
lines 21–34 and 50–61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram LayerChain Prism
variable {T K : Type} [AddCommGroup T] [DecidableEq T] [Fintype K]
    {p : Site →+ T} {k : Fin 3} {L w u v : ℕ} {t : K → ℤ}
open Twist (graphWeight)
variable {β : ℝ} {ρ : T → ℝ}
open Twist (average connected conditional)
variable [Fintype T]
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Charge (Disc joined joinSpin)
open Activation (Record pr)
open Separation (AngleLaw freeAngles wiredAngles rowLaw rowTest)
variable {N : ℕ+} {i j : Fin N} {E : ℝ}

def radii (U : T → Disc i j) := fun a => Charge.discRadius (U a)

def localRecord (p : Site →+ T) (k : Fin 3) (a : ℤ) (U : T → Disc i j) : Record i j :=
  fun x => U (p (Pi.single k a + x))

def observeAngle (hij : i ≠ j) (p : Site →+ T) (k : Fin 3) (L : ℕ) (a : ℤ)
    (F : C(Pattern N (face k L),ℝ)) (U : T → Disc i j) (z : T → Circle) : ℝ :=
  F (fun x => joinSpin hij (localRecord p k a U x.val, z (p (Pi.single k a + x.val))))

theorem face_slab (k : Fin 3) (L w : ℕ) : face k L ⊆ slab k L 0 w := by
  intro x hx
  apply slab_mono k L 0 (Nat.zero_le w)
  rw [slab_zero,mem_level]
  simpa using hx

def readSection (hij : i ≠ j) (p : Site →+ T) (k : Fin 3) (L w : ℕ) (a : ℤ)
    (P : AngleLaw i j (slab k L 0 w)) (F : C(Pattern N (face k L),ℝ)) :
    C(T → Disc i j,ℝ) :=
  let g := face_slab k L w
  ⟨fun U => P.readout hij g F (localRecord p k a U),
    (P.continuous_readout hij g F).comp (continuous_pi fun _ => continuous_apply _)⟩

variable {F : C(Pattern N (face k L),ℝ)}

omit [Fintype T] [DecidableEq T] in
theorem readSection_nonneg (hij : i ≠ j) (p : Site →+ T) (a : ℤ)
    (P : AngleLaw i j (slab k L 0 w)) (hf : ∀ x, 0 ≤ F x) (U : T → Disc i j) :
    0 ≤ readSection hij p k L w a P F U :=
  P.readout_nonneg hij (face_slab _ _ _) hf _

omit [Fintype T] [DecidableEq T] in
theorem continuous_observeAngle (hij : i ≠ j) (p : Site →+ T) (a : ℤ)
    (F : C(Pattern N (face k L),ℝ)) (U : T → Disc i j) :
    Continuous (observeAngle hij p k L a F U) :=
  F.continuous.comp (continuous_pi fun _ =>
    (Charge.continuous_joinSpin hij).comp (continuous_const.prodMk (continuous_apply _)))

omit [Fintype T] in
theorem observeAngle_congr (hij : i ≠ j) (p : Site →+ T) (a : ℤ)
    (F : C(Pattern N (face k L),ℝ)) (U : T → Disc i j) (z v : T → Circle)
    (he : ∀ x ∈ region p k L a 0, z x = v x) :
    observeAngle hij p k L a F U z = observeAngle hij p k L a F U v := by
  refine congrArg F (funext fun x => ?_)
  have hm : Pi.single k a + x.val ∈ slab k L a 0 := by
    rw [slab_zero,level,mem_move]
    exact x.property
  exact congrArg (fun b => joinSpin hij (localRecord p k a U x.val,b))
    (he _ (Finset.mem_image_of_mem p hm))

omit [Fintype T] [DecidableEq T] in
theorem observeAngle_slide (hij : i ≠ j) (p : Site →+ T) (a : ℤ)
    (F : C(Pattern N (face k L),ℝ)) (U : T → Disc i j) {D : Finset Site} (g : face k L ⊆ D) :
    observeAngle hij p k L a F U = fun z =>
      rowTest hij g F (localRecord p k a U) (fun x => slide (p (Pi.single k a)) z (p x.val)) := by
  funext z
  simp only [observeAngle,rowTest,ContinuousMap.coe_mk,slide,map_add]

omit [Fintype T] in
theorem localRecord_congr (a : ℤ) {U V : T → Disc i j}
    (he : ∀ x ∈ region p k L a w, U x = V x) :
    ∀ x ∈ slab k L 0 w, localRecord p k a U x = localRecord p k a V x := by
  intro x hx
  apply he
  apply Finset.mem_image_of_mem
  rw [slab_move,mem_move]
  exact hx

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
