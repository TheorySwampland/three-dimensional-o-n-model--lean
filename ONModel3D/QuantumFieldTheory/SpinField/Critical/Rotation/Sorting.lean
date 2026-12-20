module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Transfer
public import NonzeroQFT.AngularSortedStrip

/-! Sort the coordinates and the labels by exactly the same
permutation. On a generic plane orbit every real angle admits a
coordinate chart, including angles at which the first axis fails
to order two insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Function Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeConfigRotation planeConfigRotation_add planeRotation_swap_apply
    GenericProjectedConfig rotationConfigEquiv_apply exists_strictMono_time_reindex
    LocalAngularStripEstimate angularVerticalStrip mem_angularVerticalStrip)

variable {N : ℕ+} {n : ℕ} {K : Kernel N} {M : MomentFamily N}
  {i j : Fin 3} {x : Config 2 n}

/-- The bound on a local vertical strip at real angle t. -/
def StripAt (p : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ (r C : ℝ) (F : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
    DifferentiableOn ℂ F (angularVerticalStrip t r) ∧
    (∀ v : ℝ, |v-t| < r → F v = p v) ∧
    ∀ z ∈ angularVerticalStrip t r, ‖F z‖ ≤ C * (1 + |z.im|) * Real.exp (3 * |z.im|)

def SortedStrips (K : Kernel N) (n : ℕ) : Prop :=
  ∀ (l : Fin n → Fin N) (i j : Fin 3) (hij : i ≠ j) (y : Config 2 n),
    StrictMono (fun a => y a i) →
    StripAt (fun t => (K n l (planeConfigRotation i j hij t y) : ℂ)) 0

theorem StripAt.shift {p q : ℝ → ℂ} {t : ℝ} (hp : StripAt p 0)
    (he : ∀ s, p (s-t) = q s) : StripAt q t := by
  obtain ⟨r,C,F,hr,hC,hF,hp,hb⟩ := hp
  have ht : MapsTo (fun z : ℂ => z - t) (angularVerticalStrip t r)
      (angularVerticalStrip 0 r) := by
    intro z hz
    simpa only [mem_angularVerticalStrip,Complex.sub_re,Complex.ofReal_re,sub_zero] using hz
  refine ⟨r,C,fun z => F (z-t),hr,hC,
    hF.comp (differentiable_id.sub_const _).differentiableOn ht,?_,?_⟩
  · intro s hs
    change F ((s:ℂ) - t) = q s
    rw [← Complex.ofReal_sub,hp _ (by simpa only [sub_zero] using hs),he]
  · intro z hz
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hb _ (ht hz)

theorem StripAt.reverse {p q : ℝ → ℂ} {t : ℝ} (hp : StripAt p (-t))
    (he : ∀ s, p (-s) = q s) : StripAt q t := by
  obtain ⟨r,C,F,hr,hC,hF,hp,hb⟩ := hp
  have ht : MapsTo (fun z : ℂ => -z) (angularVerticalStrip t r) (angularVerticalStrip (-t) r) := by
    intro z hz
    change |(-z).re - -t| < r
    rw [Complex.neg_re,show -z.re - -t = -(z.re-t) by ring,abs_neg]
    exact hz
  refine ⟨r,C,fun z => F (-z),hr,hC,hF.comp differentiable_id.neg.differentiableOn ht,?_,?_⟩
  · intro s hs
    have hv : |-s - -t| < r := by rwa [show -s - -t = -(s-t) by ring,abs_neg]
    change F (-(s:ℂ)) = q s
    rw [← Complex.ofReal_neg,hp _ hv,he]
  · intro z hz
    simpa only [Complex.neg_im,abs_neg] using hb _ (ht hz)

theorem generic_chart (hx : GenericProjectedConfig i j x) (hij : i ≠ j) (s : ℝ) :
    planeConfigRotation i j hij s x ∈ chart n := by
  rcases hx.injective_projection_or hij s with h | h
  · exact ⟨i,h⟩
  · exact ⟨j,h⟩

theorem SortedStrips.at_axis (h : SortedStrips K n) (hd : ChartDensity M K)
    (l : Fin n → Fin N) (hij : i ≠ j) (x : Config 2 n) (t : ℝ)
    (hx : ∀ s, planeConfigRotation i j hij s x ∈ chart n)
    (hi : Injective fun a => planeConfigRotation i j hij t x a i) :
    StripAt (fun s => (K n l (planeConfigRotation i j hij s x) : ℂ)) t := by
  let y := planeConfigRotation i j hij t x
  obtain ⟨π,hπ⟩ := exists_strictMono_time_reindex i y hi
  refine (h (l ∘ π) i j hij (y ∘ π) hπ).shift ?_
  intro s
  have he : planeConfigRotation i j hij (s-t) (y ∘ π) =
      planeConfigRotation i j hij s x ∘ π := by
    have ht := planeConfigRotation_add i j hij (s-t) t x
    rw [sub_add_cancel] at ht
    exact congrArg (fun z : Config 2 n => z ∘ π) ht.symm
  exact congrArg Complex.ofReal ((congrArg (K n (l ∘ π)) he).trans (hd.permutation n l π _ (hx s)))

theorem SortedStrips.generic (h : SortedStrips K n) (hd : ChartDensity M K)
    (l : Fin n → Fin N) (hij : i ≠ j) (hx : GenericProjectedConfig i j x) :
    LocalAngularStripEstimate fun s => (K n l (planeConfigRotation i j hij s x) : ℂ) := by
  intro t
  have hc := generic_chart hx hij
  rcases hx.injective_projection_or hij t with hi | hj
  · exact h.at_axis hd l hij x t hc hi
  have hrev (s : ℝ) :
      planeConfigRotation j i hij.symm (-s) x = planeConfigRotation i j hij s x :=
    funext fun a => planeRotation_swap_apply hij s (x a)
  have hc' (s : ℝ) : planeConfigRotation j i hij.symm s x ∈ chart n := by
    simpa only [← hrev (-s),neg_neg] using hc (-s)
  have hj' : Injective fun a => planeConfigRotation j i hij.symm (-t) x a j := by
    rwa [hrev]
  exact (h.at_axis hd l hij.symm x (-t) hc' hj').reverse
    (fun s => congrArg (fun y => (K n l y : ℂ)) (hrev s))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
