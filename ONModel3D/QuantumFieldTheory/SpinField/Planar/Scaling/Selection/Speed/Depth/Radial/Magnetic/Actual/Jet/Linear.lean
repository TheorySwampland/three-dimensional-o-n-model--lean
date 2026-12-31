module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Sigma
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ray.Series
import Mathlib.Tactic.Abel

/-! Linear projections of the interpolated output. Passing from
a Hilbert vector to its canonical layers and taking a finite test of
a signed row preserve the chosen degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Finset Reference Meet.Weight
open Meet.Reading (positive Hilbert)
open Chain.Scale.Report.Gain.Carrier (canon)
open Word.Arm (Sampling)
open scoped Classical

variable {X E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {k : ℕ}

theorem Graded.pair {u : X → E} {v : X → F} (hu : Graded k u) (hv : Graded k v) :
    Graded k (fun x => (u x,v x)) := by
  intro p x
  apply Prod.ext
  · simp only [assemble,Prod.fst_sum,Prod.smul_fst,Function.comp_apply]
    exact hu p x
  simp only [assemble,Prod.snd_sum,Prod.smul_snd,Function.comp_apply]
  exact hv p x

theorem Graded.scalar {u : X → ℝ} (h : Graded k u) (p : Sampling X k) :
    ∃ L : Coeff X ℝ k, ∀ x, L (fun _ => x) = u x :=
  ⟨p.restore (u ∘ p.point),fun x => (assemble_scalar _ _ _).symm.trans (h p x)⟩

variable {A : Type} {s : ℕ}

theorem Graded.law {u : X → Reverse.Row A s} (h : Graded k u) (p : Sampling X k) :
    Ray.graded k u := by
  intro f
  let L : Reverse.Row A s →ₗ[ℝ] ℝ := ⟨⟨fun G => G f,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  exact (h.map L).scalar p

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A}

def canonical (hp : ∀ S x, 0 < entries p S x) : Hilbert p →ₗ[ℝ] Update.Layers A where
  toFun := canon hp
  map_add' u v := by
    funext r x
    cases r with
    | zero => simp only [canon,Chain.Scale.Report.Gain.Carrier.inner,sub_zero,map_add,Pi.add_apply]
    | succ r =>
      simp only [canon,Chain.Scale.Report.Gain.Carrier.inner,map_add,map_sub,Pi.add_apply]
      abel
  map_smul' c u := by
    funext r x
    cases r <;> simp only [canon,Chain.Scale.Report.Gain.Carrier.inner,sub_zero,
      map_smul,← smul_sub,Pi.smul_apply,RingHom.id_apply]

theorem point_grade {q : ℕ → Letters A} {κ : ℝ}
    (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    {Y : X → Field q} {F : X → Law A s} (j n : ℕ)
    (hy : Graded (n+1) (fun x => Y x n j))
    (hf : Graded (n+1) (fun x => F x n (j+1))) :
    Graded (n+1) (fun x => point hκ hq (Y x) (F x) j n) :=
  (hy.map (canonical (positive (hq j) hκ))).pair hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
