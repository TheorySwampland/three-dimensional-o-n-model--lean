module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic

/-! Restriction keeps all probe labels in the volume. Joint continuity
in the bare edge allows the two-point coefficient to vary with it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

theorem continuous_physicalPair_param (i j : Site) :
    Continuous (Function.uncurry fun G : ℝ => Response.physicalPair G i j) := by
  have ho (k : Site) : Continuous (fun x : ℝ × Sample Site => overlap x.2 k / 2) :=
    ((continuous_overlap k).comp continuous_snd).div_const 2
  have hw (p n : Legs) : Continuous (fun x : ℝ × Sample Site => word (spin x.2) p n) :=
    (continuous_word continuous_spin p n).comp continuous_snd
  have hG : Continuous (fun x : ℝ × Sample Site => x.1) := continuous_fst
  exact (((ho i).mul (ho j) |>.add ((hw _ _).div_const 2)).sub
    ((continuous_const.mul hG).mul
      (((((hw _ _).add (hw _ _)).sub (hw _ _)).sub (hw _ _)).div_const 2))).add (hG.pow 2)

theorem continuous_triple (i j k : Site) : Continuous (triple i j k) :=
  ((Probe.continuous_single i).mul (Probe.continuous_single j)).mul (Probe.continuous_single k)

variable (Λ : Finset Site)

theorem physicalPair_restrict (G : ℝ) (i j : ↥Λ) (s : Sample Site) :
    Response.physicalPair G i j (restrict Λ s) = Response.physicalPair G i.val j.val s := by
  simp only [Response.physicalPair, word_spin_restrict]
  rfl

theorem single_restrict (i : ↥Λ) (s : Sample Site) :
    Probe.single i (restrict Λ s) = Probe.single i.val s := rfl

theorem triple_restrict (i j k : ↥Λ) (s : Sample Site) :
    Probe.single i (restrict Λ s) * Probe.single j (restrict Λ s) * Probe.single k (restrict Λ s) =
      triple i.val j.val k.val s := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
