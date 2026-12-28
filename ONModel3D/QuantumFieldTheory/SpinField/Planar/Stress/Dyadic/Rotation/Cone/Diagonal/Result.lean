module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Result.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Cut

/-!
# Diagonal Fourier continuations for the axial lattice words

Reflecting one translation coordinate exchanges the two local words.
Exchanging the coordinates exchanges the normal and the tangent.
Thus all four one-sided tails use the same trace estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Spectrum (HalfWord)

variable {ν : Grid.Law} {t i : Fin 3}
    {N M : Normal} {F G : Observable} {c : Table}

theorem Direction.slices (h : Direction c) (h' : Direction (Function.swap c)) :
    Diamond.Slice (fourier (repair c)) ∧
      Diamond.Slice (Function.swap (fourier (repair c))) := by
  rw [← repaired_fourier_swap]
  obtain ⟨hp,hn⟩ := h.filtered h'
  obtain ⟨hp',hn'⟩ := h'.filtered h
  exact ⟨slice (h.summable h') hp hn, slice (h'.summable h) hp' hn'⟩

theorem trace_direction (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G) (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) :
    Direction (trace ν N.v M.v F G) := by
  obtain ⟨B,_,hB⟩ := trace_decay hν hF hG hNM
  refine ⟨⟨B,hB⟩, trace_tail hν hF hG hNM hMN (.inl rfl), ?_⟩
  have he (s : ℤ) : trace ν N.v M.v F G (-s) = trace ν N.v (-M.v) G F s :=
    funext (trace_swap hν N.v M.v F G s)
  simp only [he]
  exact trace_tail hν hG hF hNM hMN (.inr rfl)

theorem axial_direction (hν : IsFreeBoundaryState betaChi ν) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Direction (diagonal (axial ν t i w) a) ∧
      Direction (Function.swap (diagonal (axial ν t i w) a)) := by
  obtain ⟨N,M,F,G,hNM,hMN,hF,hG,he⟩ := axial_trace hν hi w a
  have hs : Function.swap (trace ν N.v M.v F G) = trace ν M.v N.v F G := by
    funext s r
    exact trace_flip ν N.v M.v F G r s
  rw [he, hs]
  exact ⟨trace_direction hν hF hG hNM hMN, trace_direction hν hF hG hMN hNM⟩

theorem axial_summable (hν : IsFreeBoundaryState betaChi ν) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Summable (Function.uncurry (repair (diagonal (axial ν t i w) a))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.summable h'

theorem axial_slices (hν : IsFreeBoundaryState betaChi ν) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Diamond.Slice (fourier (repair (diagonal (axial ν t i w) a))) ∧
      Diamond.Slice (Function.swap (fourier (repair (diagonal (axial ν t i w) a)))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.slices h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
