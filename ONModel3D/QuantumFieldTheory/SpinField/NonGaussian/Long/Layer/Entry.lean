module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Layer.Suffix

/-! Use one chronological entry for an entire fine cell. Its enlarged test contains the event of each of the old endpoints in the cell, independently of the fresh wave. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
namespace Layer

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I}

def child (p : Layer) (j : ℕ) : Segment := ⟨p.index j,p.s.v,true⟩

def arrives (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  ∃ z ∈ w, enlarged (p.K+6) (p.index j) b (loc z)

def time (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  firstStep loc (p.K+6) (p.child j) w b

def entryPoint (p : Layer) (loc : I → Site) (j : ℕ) (w : List I) (b : Site) :=
  point (position loc w (p.time loc j w b))

def common (p : Layer) (loc : I → Site) (j : ℕ) (ω : Table) (b : Site) (w : List I) :=
  First (enlarged (p.K+6) (p.index j) b ∘ loc)
    (fun i => Inside p.origin (8*p.size 0) (point (loc i)) →
      p.level j ω (point (loc i)) ≤ p.level j ω (center (p.index j) b) +
        32 * p.size j * ‖p.gradient ω‖) w

theorem common.congr (h : tile (p.index j) y = tile (p.index j) b) :
    p.common loc j ω y w ↔ p.common loc j ω b w := by
  simp only [common,enlarged,Function.comp_def,center_congr h]

theorem common.arrives (h : p.common loc j ω b w) : p.arrives loc j w b :=
  First.hit_mem h

theorem Valid.common_of_passes (hp : p.Valid) (hj : j ≤ p.k) (hn : p.near j b)
    (hh : p.passes loc j ω b w) : p.common loc j ω b w := by
  have h₀ := p.size_pos 0
  have hc := hp.lip hj ω (x := point b) (y := center (p.index j) b)
    (by linarith only [hn.bound,h₀]) (by linarith only [hn.center,h₀])
  have he : ‖point b - center (p.index j) b‖ ≤ p.size j := center_near _ _
  have ht := (abs_le.mp hc).2.trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine First.weaken hh ?_ ?_
  · intro i hi
    refine ((inside_cell (p.index j) b).trans hi).mono ?_
    change p.size j / 2 + (p.K+4)*p.size j ≤ (p.K+6)*p.size j
    linarith only [p.size_pos j]
  · intro i hi hi'
    linarith only [ht,hi hi']

theorem arrives.close (hh : p.arrives loc j w b) :
    ‖p.entryPoint loc j w b-center (p.index j) b‖ ≤ 2*(p.K+6)*p.size j :=
  hit_close (s := p.child j) hh

theorem Valid.entry_inside (hp : p.Valid) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : p.near j b) (he : p.arrives loc j w b) :
    Inside p.origin (8*p.size 0) (p.entryPoint loc j w b) := by
  have hi := entry_hit (loc := loc) (P := enlarged (p.K+6) (p.index j) b) he
  refine ((hb.trans (inside_cell (p.index j) b).symm).trans hi).mono ?_
  change p.size 0 / 2 + p.size j + p.size j / 2 + (p.K+6)*p.size j ≤ 8*p.size 0
  linarith only [hp.scale hj hf,p.size_le j,p.size_pos 0]

theorem Valid.pass_before (hp : p.Valid) (hh : h < j) (hj : j ≤ p.k) (hf : p.fine j)
    (hb : p.near j b) (hy : p.near j y) (he : p.arrives loc j w y)
    {c : Coeff} (hc : p.common loc j (p.replace h ω c) b w)
    (ht : p.time loc j w y < p.time loc j w b) :
    p.current h ω c (p.suffix h j ω (p.entryPoint loc j w y)) ≤
      p.current h ω c (p.suffix h j ω (center (p.index j) b)) +
        64 * p.size j * ‖fderiv ℝ (p.current h ω c) (p.suffix h j ω (center (p.index j) b))‖ := by
  have hu := earlier (loc := loc)
    (P := fun z => Inside p.origin (8*p.size 0) (point z) →
      p.level j (p.replace h ω c) (point z) ≤
        p.level j (p.replace h ω c) (center (p.index j) b) +
        32 * p.size j * ‖p.gradient (p.replace h ω c)‖)
    hc ht (hp.entry_inside hj hf hy he)
  rw [hp.peel hh hj,hp.gradient_replace] at hu
  refine hu.trans (add_le_add le_rfl ?_)
  have hv := hp.current_gradient hh hj ω c
    (x := center (p.index j) b) (by linarith only [hb.center,p.size_pos 0])
  linarith only [mul_le_mul_of_nonneg_left hv (p.size_pos j).le]

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
