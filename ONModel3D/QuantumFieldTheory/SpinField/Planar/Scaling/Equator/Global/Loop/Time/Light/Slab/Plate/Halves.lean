module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Split

/-! # Separate the two lifted halves of a reflected periodic section -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open UniqueCFT.Entropy

variable {T m b : ℕ+} {n d h R : ℕ} {τ : ℤ}

/-- Lift a single periodic projection to the plate centered inside
the corresponding half of the spatial circle. -/
private theorem lift_event (e : Event n) (second : Bool)
    (hr : 2 ≤ R) (hm : m.val = 2*d) (hmT : m.val ∣ T.val / 2)
    (hD : h + 32*R ≤ d)
    (ht : ∃ late : Bool,
      |e.time - (τ + (if late then ((T.val/2:ℕ):ℤ) else 0))| ≤ 2*(R:ℤ))
    (hx : ∀ z ∈ e.probe.region,
      |2*(e.pose.atSite z 0 - (if second then 0 else (d:ℤ))) - d| + 30*R ≤ h) :
    ∃ v : ℤ, ∀ z ∈ e.probe.region,
      let start := τ + (((d-h)/2:ℕ):ℤ) + (d:ℤ) + if second then (d:ℤ) else 0
      let u := e.time + e.pose.atSite z 0 - start + v*m.val
      8*(R:ℤ) ≤ u ∧ u ≤ (h:ℤ)-8*R := by
  obtain ⟨late,ht⟩ := ht
  obtain ⟨l,hl⟩ := hmT
  have hu : ∃ w : ℤ, (if late then ((T.val/2:ℕ):ℤ) else 0) = w*m.val := by
    cases late
    · exact ⟨0,by simp⟩
    · exact ⟨l,by simp [hl,mul_comm]⟩
  obtain ⟨w,hw⟩ := hu
  rw [hw,abs_le] at ht
  refine ⟨(if second then 1 else 0)-w, fun z hz => ?_⟩
  have ha := hx z hz
  rw [abs_eq_max_neg] at ha
  dsimp only
  rw [sub_mul]
  cases second <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_mul,one_mul] at ha ⊢ <;> omega

variable {I : Type*} [Fintype I] [DecidableEq I] {r N stride : ℕ} {a M q : ℝ}

/-- The two halves of the spatial period contribute two wide tilted
plates. Translate all events in the second half together. -/
theorem Budget.halves (hc : Budget n r T m b a M) (hw : Window T h R r)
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
    Samples N (Real.exp M) q (fun j : ℤ => average T m b Finset.univ (east E S (stride*j))) := by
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
