module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Transform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Turn.Diagonal.Moment

/-! The axial slices of the spectral measure are summable in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Diagonal

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Rotation Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

section

variable {β : ℝ}

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}

variable {M : Normal}

private theorem summable_row (hν : Row β ν)
    (hF : Diagonal.Local ν F) (hG : Diagonal.Local ν G) (hMN : M.ht N.v = 0)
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

private theorem packet_limit (hν : Row β ν)
    (hF : Side ν N F) (hG : Side ν N G) (hw : N.ht w = 0)
    (hf : Summable (difference (trace ν N.v w (Diagonal.flip N F) F 0)))
    (hg : Summable (difference (trace ν N.v w (Diagonal.flip N G) G 0)))
    (ha : ∀ n : ℕ, Summable (difference (trace ν N.v w (Diagonal.flip N G) F n)))
    (p : ℝ) :
    ∃ φ : C(UnitInterval,ℂ) →L[ℂ] ℂ,
      ‖φ‖ ≤ (∑' i, |difference (trace ν N.v w (Diagonal.flip N F) F 0) i|) +
        (∑' i, |difference (trace ν N.v w (Diagonal.flip N G) G 0) i|) ∧
      ∀ n : ℕ, φ (monomial n) =
        ∑' j, (difference (trace ν N.v w (Diagonal.flip N G) F n) j : ℂ) * wave j p := by
  choose V hV he using fun m => packet_moments hν hF hG hw hf hg m p
  refine exists_moment_limit _ (add_nonneg (tsum_nonneg fun _ => abs_nonneg _)
    (tsum_nonneg fun _ => abs_nonneg _)) V hV _ fun n => ?_
  simp only [he]
  exact packet_tendsto p (ha n)

/-- Apply the transverse difference before taking the Fourier series.
The bound on the resulting functional is independent of the frequency. -/
theorem trace_tail (hν : Row β ν)
    (hF : Diagonal.Local ν F) (hG : Diagonal.Local ν G)
    (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) (hw : w = M.v ∨ w = -M.v) :
    Tail (fun i j => difference (trace ν N.v w F G i) j) := by
  obtain ⟨m,A,B,hA,hB,he⟩ := cut hν N hF hG
  have h : N.ht w = 0 := by
    rcases hw with rfl|rfl
    · exact hNM
    rw [map_neg,hNM,neg_zero]
  have ha := summable_row hν ((Local.flip hA.toLocal) hν N) hA.toLocal hMN hw 0
  have hb := summable_row hν ((Local.flip hB.toLocal) hν N) hB.toLocal hMN hw 0
  have hd := summable_row hν ((Local.flip hB.toLocal) hν N) hA.toLocal hMN hw
  choose V hV hv using packet_limit hν hA hB h ha hb (fun n => hd n)
  refine ⟨m,_,V,hV,fun n p => ?_⟩
  simp only [hv,show trace ν N.v w F G ((m:ℤ)+n) = trace ν N.v w (Diagonal.flip N B) A n from
    funext (he w n)]

end

section

variable {β : ℝ}

open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Spectrum (HalfWord)

variable {ν : Grid.Law} {t i : Fin 3}
    {N M : Normal} {F G : Observable} {c : Table}

theorem trace_direction (hν : Row β ν)
    (hF : Diagonal.Local ν F) (hG : Diagonal.Local ν G) (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) :
    Direction (trace ν N.v M.v F G) := by
  obtain ⟨B,_,hB⟩ := trace_decay hν hF hG hNM
  refine ⟨⟨B,hB⟩, trace_tail hν hF hG hNM hMN (.inl rfl), ?_⟩
  have he (s : ℤ) : trace ν N.v M.v F G (-s) = trace ν N.v (-M.v) G F s :=
    funext (trace_swap hν N.v M.v F G s)
  simp only [he]
  exact trace_tail hν hG hF hNM hMN (.inr rfl)

theorem axial_direction (hν : Row β ν) (hi : i ≠ t)
    (w : Spectrum.HalfWord t) (a : ℤ) :
    Direction (diagonal (axial ν t i w) a) ∧
      Direction (Function.swap (diagonal (axial ν t i w) a)) := by
  obtain ⟨N,M,F,G,hNM,hMN,hF,hG,he⟩ := axial_trace hν hi w a
  have hs : Function.swap (trace ν N.v M.v F G) = trace ν M.v N.v F G := by
    funext s r
    exact trace_flip ν N.v M.v F G r s
  rw [he, hs]
  exact ⟨trace_direction hν hF hG hNM hMN, trace_direction hν hF hG hMN hNM⟩

theorem axial_summable (hν : Row β ν) (hi : i ≠ t)
    (w : Spectrum.HalfWord t) (a : ℤ) :
    Summable (Function.uncurry (repair (diagonal (axial ν t i w) a))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.summable h'

theorem axial_slices (hν : Row β ν) (hi : i ≠ t)
    (w : Spectrum.HalfWord t) (a : ℤ) :
    Diamond.Slice (fourier (repair (diagonal (axial ν t i w) a))) ∧
      Diamond.Slice (Function.swap (fourier (repair (diagonal (axial ν t i w) a)))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.slices h'

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation.Cone.Diagonal
end
