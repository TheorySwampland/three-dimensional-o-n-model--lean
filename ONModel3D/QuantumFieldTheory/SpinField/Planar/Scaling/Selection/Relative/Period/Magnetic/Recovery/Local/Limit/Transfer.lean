module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Balance
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Pass the total and recurrence identities to the stationary
point. At a finite depth no contraction of the private update is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}


variable {I : Type} {A : ℕ → E →L[ℝ] E} {B : ℕ → E} {C : Cell E I}

def drive (C : Cell E I) (A T : ℕ → E →L[ℝ] E) (B : ℕ → E) (n : ℕ) : E :=
  A n C.background - T n C.background + B n

def orbit (C : Cell E I) (A T : ℕ → E →L[ℝ] E) (B : ℕ → E) (x : E) :=
  sequence T (drive C A T B) x

theorem orbit_step (j : ℕ) :
    orbit C A T B d (j+1) = T j (orbit C A T B d j) + drive C A T B j := rfl

structure Approach (C : Cell E I) (A T : ℕ → E →L[ℝ] E) (B : ℕ → E) : Prop where
  direct : Tendsto A atTop (𝓝 C.direct)
  compressed : Tendsto T atTop (𝓝 C.compressed)
  outer : Tendsto B atTop (𝓝 C.outer)
  null_direct : ∀ j v, v ∈ C.kernel → A j v ∈ C.kernel
  null_compressed : ∀ j v, v ∈ C.kernel → T j v ∈ C.kernel
  replace : ∀ j v, A j (C.project v) - T j (C.project v) ∈ C.kernel
  closed : IsClosed (C.kernel : Set E)

theorem direct_step (h : Approach C A T B) (j : ℕ)
    (p : orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel) :
    orbit C A T B d (j+1) - A j (orbit C A T B d j) - B j ∈ C.kernel := by
  have hh := C.kernel.sub_mem (h.null_compressed j _ p) (h.null_direct j _ p)
  have he := C.kernel.sub_mem hh (h.replace j (orbit C A T B d j))
  rw [orbit_step,drive]
  convert he using 1
  simp only [map_sub]
  abel

theorem converge_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : ℕ → E →L[ℝ] Y} {L : E →L[ℝ] Y}
    (h : Tendsto M atTop (𝓝 L)) (hv : Tendsto x atTop (𝓝 d)) :
    Tendsto (fun i => M i (x i)) atTop (𝓝 (L d)) := by
  have hc : Continuous (fun z : (E →L[ℝ] Y) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (L,d)).comp (h.prodMk_nhds hv)

variable [CompleteSpace E]

def response (C : Cell E I) :=
  fixed C.compressed (C.direct C.background - C.compressed C.background + C.outer)

theorem orbit_limit (h : Approach C A T B) (d : E) :
    Tendsto (orbit C A T B d) atTop (𝓝 (response C)) :=
  sequence_limit C.decay h.compressed
    (((converge_apply h.direct tendsto_const_nhds).sub
      (converge_apply h.compressed tendsto_const_nhds)).add h.outer) d

theorem recover (h : Approach C A T B) (d : E)
    (hh : ∀ j, orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel) :
    response C - C.project (response C) - C.background ∈ C.kernel ∧
      response C - C.direct (response C) - C.outer ∈ C.kernel := by
  have ht := orbit_limit h d
  constructor
  · exact h.closed.mem_of_tendsto ((ht.sub ((C.project.continuous.tendsto _).comp ht)).sub_const _)
      (.of_forall hh)
  exact h.closed.mem_of_tendsto (((ht.comp (tendsto_add_atTop_nat 1)).sub
    (converge_apply h.direct ht)).sub h.outer) (.of_forall fun j => direct_step h j (hh j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
