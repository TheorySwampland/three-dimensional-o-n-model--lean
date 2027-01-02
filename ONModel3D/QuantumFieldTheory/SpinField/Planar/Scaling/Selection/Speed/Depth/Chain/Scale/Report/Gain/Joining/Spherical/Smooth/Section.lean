module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Polarization

/-! A uniform holomorphic continuation of each ordered suffix, valid for nearby configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})
    (hk : Conformal K Δ)

open Fixed.Construction (isOpen_injective_config)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift DistinctAxisProjections)
variable {n : ℕ} {i : Fin 3} {e : Equiv.Perm (Fin n)} {k : Fin n} {x : Config 2 n}

variable (hm : Collision.HasProducts Q) (hp : PlanePositive Q) (c : Fin n → Fin 2)

def SuffixExtension (K : Kernel 2) (c : Fin n → Fin 2) (i : Fin 3) (e : Equiv.Perm (Fin n)) (k : Fin n)
    (δ B : ℝ) (y : Config 2 n) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z : ℂ | -δ < z.re} ∧
    (∀ z : ℂ, -δ < z.re → ‖G z‖ ≤ B) ∧
    ∀ t : ℝ, -δ < t → G t = (K n c (configurationSuffixShift e i k.val t y) : ℂ)

include hr hs hk hm hp in
theorem extension (hx : Function.Injective x) (ho : StrictMono (fun j => x (e.symm j) i))
    (k : Fin n) :
    ∃ δ B : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, SuffixExtension K c i e k δ B y := by
  obtain ⟨p,hx⟩ := Cut.exists_good hx ho k
  obtain ⟨B,hB⟩ := Cut.price hs p c hx
  refine ⟨p.δ,B,p.pos,?_⟩
  filter_upwards [p.nearby hx,hB] with y hy hb
  obtain ⟨G,hG,ht,hg⟩ := polarize hr hs hm hp hk (p.low c hy) (p.high c hy)
  let f (z : ℂ) := (p.δ:ℂ) + z
  have hpos (z : ℂ) (hz : -p.δ < z.re) : 0 < (f z).re := by
    unfold f
    rw [Complex.add_re,Complex.ofReal_re]
    exact neg_lt_iff_pos_add'.mp hz
  have hf : Differentiable ℂ f := (differentiable_const _).add differentiable_id
  refine ⟨G ∘ f,hG.comp hf.differentiableOn
    (fun z hz => hpos z hz),fun z hz => (hg _ (hpos z hz)).trans (hb hy),?_⟩
  intro t h
  have hδ : 0 ≤ p.δ+t := (neg_lt_iff_pos_add'.mp h).le
  change G ((p.δ:ℂ) + (t:ℂ)) = _
  rw [← Complex.ofReal_add,ht _ hδ,Cut.shifted hr hs hk p c hy hδ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
