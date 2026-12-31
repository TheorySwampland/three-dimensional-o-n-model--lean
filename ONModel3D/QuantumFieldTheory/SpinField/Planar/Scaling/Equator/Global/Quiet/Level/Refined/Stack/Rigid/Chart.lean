module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay

/-! Keep a continuous planar formula on the chosen set. Its
implementation is simultaneous for every open subset, which is
needed when deleting a seam from one of those subsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid

open Set Metric Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ComplexConjugate RealInnerProductSpace


abbrev Orth := Space ≃ₗᵢ[ℝ] Space

def Preserves (Q : Space → Space) : Prop := ∀ x y, ⟪Q x,Q y⟫ = ⟪x,y⟫

def Regular (Q : Space → Space) (A : Set ℂ) : Prop :=
  ∃ ε > (0:ℝ), ∀ z ∈ A, -1+ε ≤ Q (stereo z) 0

structure Chart (Q : Space → Space) (A : Set ℂ) (f : ℂ → ℂ) : Prop where
  point : ∀ z ∈ A, stereo (f z) = Q (stereo z)
  continuous : ContinuousOn f A
  opened : ∀ B ⊆ A, IsOpen B → IsOpen (f '' B)
  bounded : Bornology.IsBounded (f '' A)
  implement : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}, Corner.Rotations G ξ → Disk.Rotation.Line G ξ →
    ∃ U : Motion H, U G.vacuum = G.vacuum ∧ (∀ T, U (ξ T) = ξ T) ∧
      ∀ B ⊆ A, IsOpen B → conjugate U (planeNet G.net B) = planeNet G.net (f '' B)

def Realizes (Q : Space → Space) (A : Set ℂ) := ∃ f, Chart Q A f

variable {Q S : Space → Space} {A B : Set ℂ} {f g : ℂ → ℂ}

theorem Chart.comp (h : Chart Q A f) (k : Chart S (f '' A) g) : Chart (S ∘ Q) A (g ∘ f) := by
  refine ⟨fun z hz => (k.point _ (mem_image_of_mem f hz)).trans
    (congrArg S (h.point z hz)),k.continuous.comp h.continuous (mapsTo_image _ _),?_,?_,?_⟩
  · intro B hb ho
    rw [image_comp]
    exact k.opened _ (image_mono hb) (h.opened _ hb ho)
  · rw [image_comp]
    exact k.bounded
  intro H _ _ _ G ξ hr hl
  obtain ⟨U,hU,hx,hu⟩ := h.implement hr hl
  obtain ⟨V,hV,hy,hv⟩ := k.implement hr hl
  refine ⟨V*U,(congrArg V hU).trans hV,fun T => (congrArg V (hx T)).trans (hy T),?_⟩
  intro B hb ho
  rw [UniqueCFT.Geometry.Wedge.conjugate_mul,hu B hb ho,image_comp]
  exact hv _ (image_mono hb) (h.opened _ hb ho)

theorem Chart.transport (h : Chart Q A f) (k : Regular S A) {R : Space → Space}
    (he : R ∘ Q = S) : Regular R (f '' A) := by
  obtain ⟨ε,hε,hk⟩ := k
  refine ⟨ε,hε,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [h.point _ hz,← Function.comp_apply (f := R) (g := Q),he]
  exact hk z hz

theorem Chart.image {Q : Orth} (h : Chart Q A f) (hb : B ⊆ A) :
    act Q B = f '' B := by
  ext z
  constructor
  · rintro ⟨w,hw,he⟩
    exact ⟨w,hw,Pivot.stereo_injective ((h.point w (hb hw)).trans he.symm)⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨w,hw,h.point w (hb hw)⟩

theorem Chart.injOn {Q : Orth} (h : Chart Q A f) : InjOn f A := by
  intro z hz w hw he
  exact Pivot.stereo_injective (Q.injective (by rw [← h.point z hz,← h.point w hw,he]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Rigid
end
