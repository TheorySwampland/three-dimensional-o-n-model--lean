module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Replace

/-! Linearity of a probe on exponentially summable layers. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe

open Finset Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open LocalTest (condition)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {κ d D D' : ℝ} {f g : ∀ r, Word A r → ℝ}

theorem replace_sub (hκ : 0 < κ) (hp : Lower p κ) (a : A) (F G : Hilbert p) :
    replace a (F - G) = replace a F - replace a G := by
  obtain ⟨h₁,h₂⟩ := replace_spec hκ hp a F
  obtain ⟨h₃,h₄⟩ := replace_spec hκ hp a G
  exact replace_eq hκ hp a (by rw [map_sub,h₁,h₃]) (by rw [map_sub,h₂,h₄,map_sub])

private theorem replace_add (hκ : 0 < κ) (hp : Lower p κ) (a : A) (F G : Hilbert p) :
    replace a (F + G) = replace a F + replace a G := by
  obtain ⟨h₁,h₂⟩ := replace_spec hκ hp a F
  obtain ⟨h₃,h₄⟩ := replace_spec hκ hp a G
  exact replace_eq hκ hp a (by rw [map_add,h₁,h₃]) (by rw [map_add,h₂,h₄,map_add])

private theorem replace_smul (hκ : 0 < κ) (hp : Lower p κ) (a : A) (F : Hilbert p) (c : ℝ) :
    replace a (c • F) = c • replace a F := by
  obtain ⟨h₁,h₂⟩ := replace_spec hκ hp a F
  exact replace_eq hκ hp a (by rw [map_smul,h₁]) (by rw [map_smul,h₂,map_smul])

theorem add (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p) (j : Index A)
    (hd : 0 < d) (hf : Decays p 2 d D f) (hg : Decays p 2 d D' g) :
    read hh j (f+g) = read hh j f + read hh j g := by
  have he (r) : (Hilbert.tests p).expand (box r) ((f+g) r) =
      (Hilbert.tests p).expand (box r) (f r) + (Hilbert.tests p).expand (box r) (g r) :=
    (Contact.expand_add p _ _ _).symm
  have h : root hh (f+g) = root hh f + root hh g := by
    rw [root,root,root,← (touch_summable hh hd le_rfl hf 0).tsum_add
      (touch_summable hh hd le_rfl hg 0)]
    exact tsum_congr fun r => by simp only [touch,packet,atom,he,map_add,sum_add_distrib]
  rw [read,read,read,h,replace_add hκ hp,replace_add hκ hp,add_sub_add_comm,inner_add_right]

theorem smul (hκ : 0 < κ) (hp : Lower p κ) (hh : Homogeneous p) (j : Index A)
    (hd : 0 < d) (hf : Decays p 2 d D f) (c : ℝ) : read hh j (c • f) = c * read hh j f := by
  have he (r) : (Hilbert.tests p).expand (box r) ((c • f) r) =
      c • (Hilbert.tests p).expand (box r) (f r) := (Contact.expand_smul p _ _ _).symm
  have h : root hh (c • f) = c • root hh f := by
    rw [root,root,← ((touch_summable hh hd le_rfl hf 0).hasSum.const_smul c).tsum_eq]
    exact tsum_congr fun r => by simp only [touch,packet,atom,he,map_smul,smul_sum]
  rw [read,read,h,replace_smul hκ hp,replace_smul hκ hp,← smul_sub,real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe
end
