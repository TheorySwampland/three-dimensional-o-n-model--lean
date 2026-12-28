module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Record
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Shield

/-! # Markov separation at a complete finite wall -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall


open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist

variable {I : Type} [Fintype I] [DecidableEq I]
  {W U V F G : (I → Circle) → ℝ} {A B R S T : Finset I} {C : ℝ}

/-- A full wall S separates observations on A from those on B. -/
def Screens (W : (I → Circle) → ℝ) (S A B : Finset I) : Prop :=
  ∀ {F G : (I → Circle) → ℝ}, Continuous F → Continuous G →
    DependsOn F (A : Set I) → DependsOn G (B : Set I) → ∀ x,
      conditional S W (fun z => F z * G z) x =
        conditional S W F x * conditional S W G x

private theorem factor_at (hu : Continuous U) (hv : Continuous V)
    (hU : DependsOn U (A : Set I)) (hV : DependsOn V (B : Set I))
    (he : ∀ z, W z = U z * V z) (h : A ∩ B ⊆ S) (x : I → Circle) :
    pinned S W x = pinned S U x * pinned S V x := by
  refine pinned_split (O := A \ S) (Finset.Subset.refl S) hu hv he ?_ ?_ x
  · intro z w hz
    refine hU (fun i hi => hz i ?_)
    by_cases hs : i ∈ S
    · exact Finset.mem_union_right _ hs
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hs⟩)
  · intro z w hz
    refine hV (fun i hi => hz i ?_)
    intro hm
    obtain ⟨ha,hs⟩ := Finset.mem_sdiff.mp hm
    exact hs (h (Finset.mem_inter.mpr ⟨ha,hi⟩))

theorem screens_of_factor (hu : Good U) (hv : Good V)
    (hU : DependsOn U (A : Set I)) (hV : DependsOn V (B : Set I))
    (he : ∀ z, W z = U z * V z) (h : A ∩ B ⊆ S) :
    Screens W S A B := by
  intro F G hf hg hF hG x
  have hFU : DependsOn (fun z => F z * U z) (A : Set I) :=
    fun _ _ e => congrArg₂ (· * ·) (hF e) (hU e)
  have hGV : DependsOn (fun z => G z * V z) (B : Set I) :=
    fun _ _ e => congrArg₂ (· * ·) (hG e) (hV e)

  have hf' := hf.fun_mul hu.cont
  have hg' := hg.fun_mul hv.cont
  unfold conditional
  rw [factor_at hu.cont hv.cont hU hV he h,
      factor_at (W := fun z => F z * G z * W z) hf' hg' hFU hGV (fun z => by rw [he]; ring) h,
      factor_at (W := fun z => F z * W z) hf' hv.cont hFU hV (fun z => by rw [he]; ring) h,
      factor_at (W := fun z => G z * W z) hu.cont hg' hU hGV (fun z => by rw [he]; ring) h]
  have h₁ := (pinned_pos S hu.cont hu.pos x).ne'
  have h₂ := (pinned_pos S hv.cont hv.pos x).ne'
  field_simp

theorem Screens.relay (h : Screens W S A B) (hw : Good W)
    (hf : Continuous F) (hg : Continuous G)
    (hF : DependsOn F (A : Set I)) (hG : DependsOn G (B : Set I)) :
    Twist.average W (fun z => F z * G z) =
      Twist.average W (fun z => conditional S W F z * G z) := by
  rw [← read_integral hw S (hf.fun_mul hg),
    average_local_mul hw (conditional_local W F S) (hw.conditional S hf) hg]
  simp only [h hf hg hF hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Wall
end
