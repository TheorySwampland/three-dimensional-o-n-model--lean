module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Finite

/-! Products and reverse readings preserve actual finite cylinder support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}
    {f g : regular hk} {I : Type*} {V W : Finset Site}

theorem Supported.zero (hk : K.push q = q) (V : Finset Site) :
    Supported V (0 : regular hk) := map_zero _

theorem Supported.add (hf : Supported V f) (hg : Supported V g) : Supported V (f+g) :=
  (map_add _ f.val g.val).trans (congrArg₂ (· + ·) hf hg)

theorem Supported.sub (hf : Supported V f) (hg : Supported V g) : Supported V (f-g) :=
  (map_sub _ f.val g.val).trans (congrArg₂ (· - ·) hf hg)

theorem Supported.smul (hf : Supported V f) (c : ℝ) : Supported V (c • f) :=
  (map_smul _ c f.val).trans (congrArg (c • ·) hf)

theorem Supported.sum (s : Finset I) (u : I → regular hk) (hu : ∀ i ∈ s, Supported V (u i)) :
    Supported V (∑ i ∈ s, u i) := by
  unfold Supported
  rw [Submodule.coe_sum,map_sum]
  exact sum_congr rfl hu

theorem Supported.mono (hf : Supported V f) (h : V ⊆ W) : Supported W f := by
  unfold Supported at *
  exact (congrArg ((source hk).localize W) hf.symm).trans
    (((source hk).localize_large h f.val).trans hf)

theorem Supported.table (hf : Supported V f) :
    ∃ a : (↥V → A) → ℝ, f.val = (Hilbert.tests q).expand V a := by
  have h := hf
  rw [Supported,Sample.localize_apply,Sample.projection] at h
  exact ⟨_,h.symm⟩

theorem Supported.times (hf : Supported V f) (hg : Supported V g) :
    Supported V (times f g) := by
  obtain ⟨a,ha⟩ := hf.table
  obtain ⟨c,hc⟩ := hg.table
  have he : (LocalTest.times f g).val = (Hilbert.tests q).expand V (a*c) := by
    apply Lp.ext
    refine (times_ae f g).trans ?_
    rw [ha,hc]
    filter_upwards [Terminal.evaluate_word q V a, Terminal.evaluate_word q V c,
      Terminal.evaluate_word q V (a*c)] with z hx hy hz
    rw [Pi.mul_apply,hx,hy,hz]
    rfl
  unfold Supported
  rw [he]
  exact (source hk).localize_expand (show V ⊆ V from le_rfl) _

theorem Supported.step (e : Estimates hk) (S : Finset Site) (f : regular hk) :
    Supported S (finite_step e S f) := by
  change (source hk).localize S (Reverse.stage (source hk) K q S f.val) =
    Reverse.stage (source hk) K q S f.val
  rw [Reverse.stage,Reverse.box_apply]
  exact (source hk).localize_expand (show S ⊆ S from le_rfl) _

theorem Supported.one (e : Estimates hk) (V : Finset Site) :
    Supported V (⟨_,regular_one e⟩ : regular hk) := by
  rw [← finite_one e V]
  exact Supported.step e V _

open Restart.Layer StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem Supported.atom {m : ℕ} {L : Channel (width m) A} (hk : L.push q = q)
    {r : ℕ} {u : Site} (hVu : move u (box r) ⊆ V) (f : Hilbert q) :
    Supported V (⟨_,atom_regular hk r u f⟩ : regular hk) :=
  (source hk).localize_expand hVu _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
