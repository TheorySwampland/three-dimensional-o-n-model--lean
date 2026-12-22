module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Square

/-! Form the common reflected Hilbert space for both harmonics from positivity on every finite family of side words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame} {I : Type} [Fintype I]

theorem support (h : Limit.Joint ν η f v) (w : I → Side P) :
    ∀ᶠ a in f, ∃ r, ∀ i j, sites (w i) (v a) j ∈ localSide P.mirror r := by
  filter_upwards [eventually_all.mpr fun i => covers h (w i)] with a ha
  have hb : ∀ᶠ r in atTop, ∀ i j, sites (w i) (v a) j ∈ box r := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    filter_upwards [Critical.box_tendsto.eventually
      (eventually_ge_atTop {sites (w i) (v a) j})] with r hr
    exact hr (Finset.mem_singleton_self _)
  obtain ⟨r,hr⟩ := hb.exists
  exact ⟨r,fun i j => ⟨hr i j,ha i j⟩⟩

variable [f.NeBot]

theorem quadratic (h : Limit.Joint ν η f v) (w : I → Side P) (c : I → ℂ) :
    let z := ∑ a, ∑ b, conj (c a) * c b * entry ν f v (w a) (w b)
    z.im = 0 ∧ 0 ≤ z.re := by
  have he := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ =>
    (entry_limit h (w a) (w b)).const_mul (conj (c a) * c b)
  have hp := (support h w).mono fun a ⟨r,hr⟩ => sum_positive h.free w c (v a) r hr
  exact ⟨tendsto_nhds_unique_of_eventuallyEq ((Complex.continuous_im.tendsto _).comp he)
    tendsto_const_nhds (hp.mono fun _ ha => ha.1),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp he) (hp.mono fun _ ha => ha.2)⟩

theorem hermitian (h : Limit.Joint ν η f v) (w u : Side P) :
    conj (entry ν f v u w) = entry ν f v w u := by
  have he := (quadratic h ![w,u] ![1,Complex.I]).1
  simp [Fin.sum_univ_two,entry] at he ⊢
  rw [← sub_eq_add_neg] at he
  exact (sub_eq_zero.mp he).symm

theorem nonneg (h : Limit.Joint ν η f v) (x : Side P →₀ ℂ) :
    0 ≤ (gramForm (entry ν f v) x x).re := by
  classical
  have hh := (quadratic h (fun i : ↥x.support => i.val) (fun i => x i.val)).2
  let A (w u : Side P) := conj (x w) * x u * entry ν f v w u
  change 0 ≤ (∑ i : ↥x.support, ∑ j : ↥x.support, A i.val j.val).re at hh
  simp_rw [fun w => Finset.sum_coe_sort x.support (A w)] at hh
  rwa [Finset.sum_coe_sort x.support (fun w => ∑ u ∈ x.support, A w u)] at hh

def gram (h : Limit.Joint ν η f v) (P : Frame) : Gram (Side P) :=
  ⟨entry ν f v,hermitian h,nonneg h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
