module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum

/-! Both axial Fourier conditions come from the same stationary
reflection-positive law, with no comparison of temperatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace

open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open MeasureTheory Filter
open scoped Topology ComplexConjugate

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}

variable {M : Normal}

private theorem summable_row (hν : IsReflectionPositiveState ν.toMeasure)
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

private theorem packet_limit (hν : IsReflectionPositiveState ν.toMeasure)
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
theorem trace_tail (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Local ν F) (hG : Local ν G)
    (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) (hw : w = M.v ∨ w = -M.v) :
    Tail (fun i j => difference (trace ν N.v w F G i) j) := by
  obtain ⟨m,A,B,hA,hB,he⟩ := cut hν N hF hG
  have h : N.ht w = 0 := by
    rcases hw with rfl|rfl
    · exact hNM
    rw [map_neg,hNM,neg_zero]
  have ha := summable_row hν (local_flip hA.toLocal hν N) hA.toLocal hMN hw 0
  have hb := summable_row hν (local_flip hB.toLocal hν N) hB.toLocal hMN hw 0
  have hd := summable_row hν (local_flip hB.toLocal hν N) hA.toLocal hMN hw
  choose V hV hv using packet_limit hν hA hB h ha hb (fun n => hd n)
  refine ⟨m,_,V,hV,fun n p => ?_⟩
  simp only [hv,show trace ν N.v w F G ((m:ℤ)+n) = trace ν N.v w (Diagonal.flip N B) A n from
    funext (he w n)]

variable {t i : Fin 3}

theorem axial_trace (hν : IsReflectionPositiveState ν.toMeasure) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    ∃ (N M : Normal) (F G : Observable), N.ht M.v = 0 ∧ M.ht N.v = 0 ∧
      Local ν F ∧ Local ν G ∧ diagonal (axial ν t i w) a = trace ν N.v M.v F G := by
  let N := Normal.diag t i hi.symm 1 (.inl rfl)
  let M := Normal.diag t i hi.symm (-1) (.inr rfl)
  have hw := local_read ν w
  refine ⟨N,M,Diagonal.flip (Normal.axis t) w.read, move (along t a) w.read, ?_, ?_,
    local_flip hw hν _, local_move hw hν _, ?_⟩
  · simp [N,M,hi,hi.symm]
  · simp [N,M,hi,hi.symm]
  funext s u
  have h : s • N.v + u • M.v + along t a = along t (a+s+u) + along i (s-u) := by
    funext k
    simp only [N,M,Normal.diag_v,along,Pi.smul_apply,Pi.add_apply,Pi.single_apply,smul_eq_mul]
    split_ifs <;> ring
  simp only [trace,move_move,h,Diagonal.flip,Normal.axis_mirror]
  rfl

theorem trace_direction (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Local ν F) (hG : Local ν G) (hNM : N.ht M.v = 0) (hMN : M.ht N.v = 0) :
    Direction (trace ν N.v M.v F G) := by
  obtain ⟨B,_,hB⟩ := trace_decay hν hF hG hNM
  refine ⟨⟨B,hB⟩, trace_tail hν hF hG hNM hMN (.inl rfl), ?_⟩
  have he (s : ℤ) : trace ν N.v M.v F G (-s) = trace ν N.v (-M.v) G F s :=
    funext (trace_swap hν N.v M.v F G s)
  simp only [he]
  exact trace_tail hν hG hF hNM hMN (.inr rfl)

theorem axial_direction (hν : IsReflectionPositiveState ν.toMeasure) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Direction (diagonal (axial ν t i w) a) ∧
      Direction (Function.swap (diagonal (axial ν t i w) a)) := by
  obtain ⟨N,M,F,G,hNM,hMN,hF,hG,he⟩ := axial_trace hν hi w a
  have hs : Function.swap (trace ν N.v M.v F G) = trace ν M.v N.v F G := by
    funext s r
    exact trace_flip ν N.v M.v F G r s
  rw [he, hs]
  exact ⟨trace_direction hν hF hG hNM hMN, trace_direction hν hF hG hMN hNM⟩

theorem axial_summable (hν : IsReflectionPositiveState ν.toMeasure) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Summable (Function.uncurry (repair (diagonal (axial ν t i w) a))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.summable h'

theorem axial_slices (hν : IsReflectionPositiveState ν.toMeasure) (hi : i ≠ t)
    (w : HalfWord t) (a : ℤ) :
    Diamond.Slice (fourier (repair (diagonal (axial ν t i w) a))) ∧
      Diamond.Slice (Function.swap (fourier (repair (diagonal (axial ν t i w) a)))) := by
  obtain ⟨h,h'⟩ := axial_direction hν hi w a
  exact h.slices h'

theorem joint_axial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {L : Spectrum.Layer ν t H} (J : Spectrum.Joint L K) (hν : IsReflectionPositiveState ν.toMeasure)
    (hi : i ≠ t) : J.Axial i :=
  Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial.bound J hi
    (axial_summable hν hi) (axial_slices hν hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace
end
