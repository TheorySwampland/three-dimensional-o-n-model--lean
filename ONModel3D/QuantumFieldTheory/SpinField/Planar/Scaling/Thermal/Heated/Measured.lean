module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

/-! Radial tests by actual signed windows. There are no comparison
words, limiting angular trials, or choices of a heat family in the
tests. The field limits are needed separately when passing to the
one-sided heat budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Critical Heat Filter NonGaussian
open Reheat (profile)
open scoped Topology

theorem Trial.Path.mono {f g : ℝ → Prop} {U A : ℝ → ℝ} {a B E : ℝ}
    (h : Trial.Path f U A a B E) (hm : ∀ v, f v → g v) : Trial.Path g U A a B E := by
  obtain ⟨m,hh⟩ := h
  refine ⟨m,fun r hr => ?_⟩
  obtain ⟨d,e,c,X,Y,P,R,hd,he,hj⟩ := hh r hr
  refine ⟨d,e,c,X,Y,P,R,hd,he,hj.size,hj.cost,hj.first,hj.second,fun i => ?_,hj.remainder⟩
  obtain ⟨v,hv,hi⟩ := hj.window i
  exact ⟨v,hm v hv,hi⟩

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ : ℝ}

def Measured (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (E : SingleBond) (κ : ℝ) : Prop :=
  ∀ N : ℕ, ∀ δ > (0:ℝ), ∃ (j : ℕ) (b : ℝ), 1 ≤ j ∧ 0 < b ∧
    ∀ᶠ s : ℝ in atTop, ∀ x : Table N s, 0 < x.n →
      (∀ i, ‖x.x i‖ ≤ N+2) → Apart x.x s b →
      ∃ i : Fin (2*x.n),
        let B := s ^ (min δ 1)
        Trial.Path (fun L => ∃ z : Trial.Region N, Trial.Window h E (x.left,x.right) z.val κ j s B L)
          (Terminal.unmarkedPath x P i) (Terminal.markedPath x P i)
          (s ^ (-b)) B (s ^ (-(11:ℝ)))

theorem Measured.trials (hm : Measured h E κ) (he : Insertion h E)
    (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) :
    Trial.Tests he hf hν hS hp hb hd ht hz hg κ := by
  intro N δ hδ
  obtain ⟨j,b,hj,hb',hh⟩ := hm N δ hδ
  refine ⟨j,b,hj,hb',?_⟩
  filter_upwards [eventually_ge_atTop 1,hh] with s hs hw hs' x hn hx hsep
  obtain ⟨i,hp'⟩ := hw x hn hx hsep
  refine ⟨i,hp'.mono ?_⟩
  rintro L ⟨z,hz'⟩
  let d := Trial.observe he hf hν hS hp hb hd ht hz hg hs' x z
  let y := x.sensor he hs' z.val z.property
  exact ⟨z,Trial.Window.trial (D := d) hz' he hν hS hp (hb.tendsto_T hν hp) ht.le hz hg
    (fun _ => rfl) y.distinct y.inside hs hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
