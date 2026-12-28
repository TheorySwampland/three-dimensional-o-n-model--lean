module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Limit

/-! # The transverse Fourier transform of the tail is a moment sequence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate


open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}


variable {M : Normal}

private theorem summable_row (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G) (hMN : M.ht N.v = 0)
    (hw : w = M.v ∨ w = -M.v) (s : ℤ) :
    Summable (difference (trace ν N.v w F G s)) := by
  rcases hw with rfl|rfl
  · obtain ⟨_,_,hd⟩ := trace_decay hν hF hG hMN
    have he : trace ν N.v M.v F G s = fun j => trace ν M.v N.v F G j s :=
      funext fun j => trace_flip ν N.v M.v F G s j
    rw [he]
    exact (hd s).summable
  · have hn : M.ht (-N.v) = 0 := by rw [map_neg,hMN,neg_zero]
    obtain ⟨_,_,hd⟩ := trace_decay hν hG hF hn
    have he : trace ν N.v (-M.v) F G s = fun j => trace ν M.v (-N.v) G F j s := by
      funext j
      rw [← trace_swap hν, trace_flip]
      simp only [trace, smul_neg, neg_smul]
    rw [he]
    exact (hd s).summable

private theorem packet_limit (hν : IsFreeBoundaryState betaChi ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0)
    (hf : Summable (difference (trace ν N.v w (flip N F) F 0)))
    (hg : Summable (difference (trace ν N.v w (flip N G) G 0)))
    (ha : ∀ n : ℕ, Summable (difference (trace ν N.v w (flip N G) F n)))
    (p : ℝ) :
    ∃ φ : C(UnitInterval,ℂ) →L[ℂ] ℂ,
      ‖φ‖ ≤ (∑' i, |difference (trace ν N.v w (flip N F) F 0) i|) +
        (∑' i, |difference (trace ν N.v w (flip N G) G 0) i|) ∧
      ∀ n : ℕ, φ (monomial n) =
        ∑' j, (difference (trace ν N.v w (flip N G) F n) j : ℂ) * wave j p := by
  choose V hV he using fun m => packet_moments hν hF hG hw hf hg m p
  refine exists_moment_limit _ (add_nonneg (tsum_nonneg fun _ => abs_nonneg _)
    (tsum_nonneg fun _ => abs_nonneg _)) V hV _ fun n => ?_
  simp only [he]
  exact packet_tendsto p (ha n)

/-- Apply the transverse difference before taking the Fourier series.
The bound on the resulting functional is independent of the frequency. -/
theorem trace_tail (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G)
    (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) (hw : w = M.v ∨ w = -M.v) :
    Tail (fun i j => difference (trace ν N.v w F G i) j) := by
  obtain ⟨m,A,B,hA,hB,he⟩ := cut hν N hF hG
  have h : N.ht w = 0 := by
    rcases hw with rfl|rfl
    · exact hNM
    rw [map_neg,hNM,neg_zero]
  have ha := summable_row hν (hA.toLocal.flip hν N) hA.toLocal hMN hw 0
  have hb := summable_row hν (hB.toLocal.flip hν N) hB.toLocal hMN hw 0
  have hd := summable_row hν (hB.toLocal.flip hν N) hA.toLocal hMN hw
  choose V hV hv using packet_limit hν hA hB h ha hb (fun n => hd n)
  refine ⟨m,_,V,hV,fun n p => ?_⟩
  simp only [hv,show trace ν N.v w F G ((m:ℤ)+n) = trace ν N.v w (flip N B) A n from
    funext (he w n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
