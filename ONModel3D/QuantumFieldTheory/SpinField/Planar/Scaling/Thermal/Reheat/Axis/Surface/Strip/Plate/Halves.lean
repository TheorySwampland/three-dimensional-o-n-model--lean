module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Halves

/-! # Separate the two lifted halves of a reflected periodic section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Event total diagonal east Bounded Placed Window Gaps lift_event)
open Strip.Tilt (halfMap halfMap_ne_zero)
open scoped Matrix.Norms.L2Operator

variable {β : Length.Band} {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
variable {T m b : ℕ+} {r h k R d N : ℕ} {a M q : ℝ} {u s τ : ℤ}
  {S : Finset I} {E : I → Event n}

theorem Budget.move_angle (hc : Budget β n r T m b a M)
    (hg : Gaps N d r R R q)
    (h₁ : Bounded (halfMap β n T b) (T.val*(b.val*a)) u h (angledProduct β T m b S E))
    (h₂ : Bounded (halfMap β n T b) (T.val*(b.val*a)) (u+h+2*R) k (angledProduct β T m b Sᶜ E))
    (hN : 2*R+h+2*R+k = m.val) :
    Samples N (Real.exp M) q
      (fun j : ℤ => average β T m b Finset.univ (east E S (d*j))) :=
  Gaps.angled hg hc.angle_trace h₁ h₂ hN hc.angle_cost (fun _ _ => split_angled β hc.first_dvd _ _ _)

/-- The two groups need only fit into suitable strips. Fixed padding
absorbs every unused part of the complement of the moving plate. -/
theorem Budget.two (hc : Budget β n r T m b a M)
    (hg : Gaps N d r R R q) (hw : Window T h R r)
    (h₁ : Placed S E T m b u τ h R) (h₂ : Placed Sᶜ E T m b s τ h R)
    (hl : u+h+2*R ≤ s) (hr : s+h+2*R ≤ u+m.val) :
    Samples N (Real.exp M) q (fun j : ℤ => average β T m b Finset.univ (east E S (d*j))) := by
  let k := m.val-(2*R+h+2*R)
  refine hc.move_angle (k := k) hg (Placed.bounded h₁ hc hw)
    ((Placed.bounded h₂ hc hw).expand (halfMap_ne_zero β _ _ _) hc.angle_norm hl ?_) ?_
  · dsimp [k]
    omega
  · dsimp [k]
    omega

variable {stride : ℕ}

theorem Budget.halves (hc : Budget β n r T m b a M) (hw : Window T h R r)
    (hg : Gaps N stride r R R q) (hm : m.val = 2*d) (hmT : m.val ∣ T.val / 2)
    (hD : h + 32*R ≤ d)
    (E : I → Event n) (S : Finset I)
    (ht : ∀ i, ∃ late : Bool,
      |(E i).time - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))| ≤ 2*(R:ℤ))
    (hx : ∀ i, ∀ z ∈ (E i).probe.region,
      |2*((E i).pose.atSite z 0 - (if i ∈ S then (d:ℤ) else 0)) - d| + 30*R ≤ h)
    (hi : ∀ i, Set.InjOn ((E i).pose.reduce m b) ↑(E i).probe.region)
    (hd : ∀ i j, i ≠ j → ((E i).time : ZMod T.val) = (E j).time →
      Disjoint ((E i).probe.region.image ((E i).pose.reduce m b))
        ((E j).probe.region.image ((E j).pose.reduce m b))) :
    Samples N (Real.exp M) q (fun j : ℤ => average β T m b Finset.univ (east E S (stride*j))) := by
  let u := τ + (((d-h)/2:ℕ):ℤ) + d
  have hr := hc.reserve.trans hw.margin
  have hsep (i j : I) (hij : i ≠ j) (he : (E i).time = (E j).time) :=
    hd i j hij (congrArg (fun t : ℤ => (t:ZMod T.val)) he)
  have hp : Placed S E T m b u τ h R := by
    refine ⟨fun i _ => ht i,?_,fun i _ => hi i,fun i _ j _ => hsep i j⟩
    intro i his
    have h₀ := lift_event (E i) false hr hm hmT hD (ht i) (by simpa [his] using hx i)
    simpa [u] using h₀
  have hq : Placed Sᶜ E T m b (u+d) τ h R := by
    refine ⟨fun i _ => ht i,?_,fun i _ => hi i,fun i _ j _ => hsep i j⟩
    intro i his
    have h₀ := lift_event (E i) true hr hm hmT hD (ht i)
      (by simpa [Finset.mem_compl.mp his] using hx i)
    simpa [u] using h₀
  exact hc.two hg hw hp hq (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
