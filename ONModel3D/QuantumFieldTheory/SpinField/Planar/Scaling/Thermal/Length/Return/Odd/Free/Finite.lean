module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Frame.Restrict

/-! The active frame restricts to the finite graph. The physical
insertion is unchanged once all its sites and charges are inside. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open NonGaussian StatisticalMechanics.PhaseDiagram

variable {ν : State} {v : Dose} {a b : Site → ℝ} {r : ℝ} {S : Site → Site → Prop}
    {P N : Legs} {A : Set Site}

theorem Frame.restrict (h : Frame ν v a b r S P N A) (hν : Active ν)
    (Λ : Finset Site) :
    Probe.Frame (graphOf hν Λ) (field Λ v) (field_nonneg Λ h.hv) (a ∘ Subtype.val) (b ∘ Subtype.val)
      r (trim Λ P) (trim Λ N) (Subtype.val ⁻¹' A) :=
  (Scale.restrict h.scale hν h.hv Λ).frame (field_nonneg Λ h.hv) (Separated.restrict h.sep hν Λ)
    (allowed_restrict h.allowed Λ) h.hr.le (fun i hi => h.ha i.val hi)
    (fun i hi => h.hb i.val hi) (fun i hi j hj => h.leg i.val hi j.val hj)
    (fun _ hx i hi => h.source _ (trim_mem hx) i.val hi)
    (fun i hi _ hy => h.target i.val hi _ (trim_mem hy))

variable (hν : Active ν) {Λ : Finset Site} (hv : v.support ⊆ Λ) (hp : Inside Λ P) (hn : Inside Λ N)

include hv hp hn

theorem finite_insert {F : Sample ↥Λ → ℝ} (hF : Continuous F) :
    insert (XY.freeLaw (temperature hν) Λ) v P N (fun s => F (restrict Λ s)) =
      Probe.insert (graphOf hν Λ) (field Λ v) (trim Λ P) (trim Λ N) F := by
  have h := finite_mean hν Λ (((continuous_word continuous_spin (trim Λ P) (trim Λ N)).mul
    (Replica.continuous_tilt (field Λ v))).mul hF)
  simp only [Pi.mul_apply, word_spin_restrict, cast_trim hp, cast_trim hn, tilt_restrict hv] at h
  exact h

theorem finite_insert_single (i : ↥Λ) :
    insert (XY.freeLaw (temperature hν) Λ) v P N (Probe.single i.val) =
      Probe.insert (graphOf hν Λ) (field Λ v) (trim Λ P) (trim Λ N) (Probe.single i) :=
  finite_insert hν hv hp hn (Probe.continuous_single i)

theorem finite_insert_triple (i j k : ↥Λ) :
    insert (XY.freeLaw (temperature hν) Λ) v P N (triple i.val j.val k.val) =
      Probe.insert (graphOf hν Λ) (field Λ v) (trim Λ P) (trim Λ N)
        (fun s => Probe.single i s * Probe.single j s * Probe.single k s) :=
  finite_insert hν hv hp hn (((Probe.continuous_single i).mul
    (Probe.continuous_single j)).mul (Probe.continuous_single k))

theorem finite_insert_pair (G : ℝ) (i j : ↥Λ) :
    insert (XY.freeLaw (temperature hν) Λ) v P N (Response.physicalPair G i.val j.val) =
      Probe.insert (graphOf hν Λ) (field Λ v) (trim Λ P) (trim Λ N) (Response.physicalPair G i j) := by
  have h := finite_insert hν hv hp hn (Response.continuous_physicalPair G i j)
  simp only [physicalPair_restrict] at h
  exact h

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
