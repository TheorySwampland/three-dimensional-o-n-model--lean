module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Scale

/-! Embed the reading protocol and the coarse vectors into a common coordinate
set. The enlargement leaves all likelihoods and all actual coordinates unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset Screen Report

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {S T : Finset Site} {K B : ℕ} {I : Type} [Fintype I]

/-- The reporting sites viewed in a larger coordinate set. -/
def liftProtocol (P : Protocol ↥S K) (h : S ⊆ T) : Protocol ↥T K where
  site k := ⟨(P.site k).val,h (P.site k).property⟩
  gain := P.gain
  nonneg := P.nonneg
  le_half := P.le_half
  adapted := P.adapted

theorem lifted_cond (P : Protocol ↥S K) (h : S ⊆ T) (l : ℕ)
    (F : Record K → SpinConfiguration N → ℝ) (ξ : Record K) :
    (liftProtocol P h).cond (signal i j T) ν.toMeasure l F ξ =
      P.cond (signal i j S) ν.toMeasure l F ξ := rfl

/-- Extend each vector by zero at sites not in its original domain. -/
def pad (T : Finset Site) (v : ↥S → ℝ) (x : ↥T) : ℝ :=
  if hx : x.val ∈ S then v ⟨x,hx⟩ else 0

theorem sum_pad (h : S ⊆ T) (v : ↥S → ℝ) (f : Site → ℝ) :
    ∑ x : ↥T, pad T v x * f x.val = ∑ x, v x * f x.val := by
  let e : ↥S ↪ ↥T := ⟨fun x => ⟨x,h x.property⟩,fun x y he => Subtype.ext (congrArg (fun x : ↥T => x.val) he)⟩
  rw [← sum_subset (subset_univ (univ.map e)),sum_map]
  · exact sum_congr rfl fun x _ => by rw [pad,dite_eq_left (show (e x).val ∈ S from x.property)]; rfl
  intro x _ he
  have hn : x.val ∉ S := fun hx =>
    he (mem_map.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩)
  simp [pad,hn]

omit [Fintype I] in
theorem coordinate_pad (h : S ⊆ T) (vec : I → ↥S → ℝ) :
    coordinate (signal i j T) (fun a => pad T (vec a)) =
      coordinate (signal i j S) vec := by
  funext a σ
  exact sum_pad h (vec a) (fun y => amp i j y σ)

theorem absolute_pad (h : S ⊆ T) (vec : I → ↥S → ℝ) :
    absolute (signal i j T) (fun a => pad T (vec a)) = absolute (signal i j S) vec := by
  funext σ
  unfold absolute
  refine sum_congr rfl fun a _ => ?_
  have he (x : ↥T) : |pad T (vec a) x| = pad T (fun y => |vec a y|) x := by
    unfold pad
    split <;> simp
  simp_rw [he]
  exact sum_pad h (fun y => |vec a y|) (fun y => amp i j y σ)

theorem scaled_pad {layer : I → Fin B} {vec : I → ↥S → ℝ} {α b : Fin B → ℝ} {α₀ α₁ : ℝ}
    (h : S ⊆ T) (hv : Scaled (signal i j S) ν.toMeasure layer vec α b α₀) (ha : α₀ ≤ α₁) :
    Scaled (signal i j T) ν.toMeasure layer (fun a => pad T (vec a)) α b α₁ := by
  refine ⟨hv.pos,fun l => (hv.le l).trans ha,fun l => ?_,fun a => ?_⟩
  · rw [absolute_pad h (fun v : {v // layer v = l} => vec v)]
    exact hv.total l
  · rw [coordinate_pad h]
    exact hv.single a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
