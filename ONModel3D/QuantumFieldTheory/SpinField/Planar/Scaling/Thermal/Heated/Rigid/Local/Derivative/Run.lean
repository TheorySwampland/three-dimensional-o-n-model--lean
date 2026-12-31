module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Diagonal.Scale

/-! A failed common step yields a sequence of selected records on sublinear radii, with simultaneous placement estimates on the same thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

variable {d : Fin 3} {η H c D : ℝ}

structure Run (s : Sequence ν) (d : Fin 3) (K : ℕ) (C H η c D : ℝ) where
  pick : ℕ → Record s d K C H η c D
  t : ℕ → ℝ
  pos : ∀ n, 0 < t n
  limit : Tendsto t atTop (𝓝 0)
  late : Tendsto (fun n => (pick n).i) atTop atTop
  grows : Tendsto (fun n => (pick n).j) atTop atTop
  small : Tendsto (fun n => (pick n).step) atTop (𝓝 0)
  lower : ∀ n, t n * s.n (pick n).i ≤ (pick n).j
  marks : ∀ n, Placement s (pick n).i (K+1) (t n)

theorem Sample.run (w : Sample s d K η ε) (b : Insertion.Base ν S hS p)
    (hs : s.Bounds) (ht : Turn s) (hη : 0 < η) (hε : 0 < ε) :
    ∃ C H c D, Nonempty (Run s d K C H η c D) := by
  obtain ⟨H,hH,hb⟩ := probe_high
  obtain ⟨C,hC⟩ := Sequence.window b hs ht (show 1 ≤ K+1 by omega) hη
  have hw : ∀ᶠ n in atTop, Setup s (w.index n) K (w.A n) (w.x n) (w.y n) C H η := by
    filter_upwards [w.late.eventually hC] with n hn
    have h := w.data n
    exact ⟨hn _ (h.size.trans h.fits) h.width h.large,
      ⟨h.first,h.last,h.apart,h.width⟩,h.large,hη,hb,hH⟩
  obtain ⟨v,hv,hv'⟩ := exists_seq_forall_of_frequently hw.frequently
  let N (i : ℕ) := s.n (w.index (v i))
  let f (i : ℕ) := score s (w.index (v i)) (w.x (v i)) (w.y (v i)) d
  let c := ε/(C*H)
  have hc : 0 < c := div_pos hε (mul_pos (hv' 0).window.pos hH)
  have hf (i) : c ≤ f i (w.r (v i)) (w.r (v i)) :=
    (hv' i).start d (w.data _).size (w.data _).fits (w.data _).miss
  have hl : Tendsto (fun i => (w.r (v i):ℝ)/N i) atTop (𝓝 0) := by
    have hh := (w.limit.comp hv).const_mul 2
    rw [mul_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => by positivity) fun i => ?_
    exact (div_le_iff₀ (Nat.cast_pos.mpr (s.pos _))).mpr (w.data _).upper
  have hbound (δ : ℝ) (hδ : 0 < δ) : ∃ B : ℝ, ∀ i j, w.r (v i) ≤ j → j ≤ w.A (v i) →
      δ*N i ≤ (j:ℝ) → ∀ u : ℤ, |u| ≤ (j:ℤ) → f i j u ≤ B :=
    ⟨8*(C+2*C^2*H*Real.sqrt ((1/η)^3)*C)*Real.sqrt ((1/δ)^3)/δ,
     fun i _ hj hj' hδ' _ hu => (hv' i).bounded d hδ ((w.data _).size.trans hj) hj' hδ' hu⟩
  obtain ⟨q,j,u,D,hD,hq,hj,hsel⟩ := select (n := N) (r := w.r ∘ v) (A := w.A ∘ v)
    (f := f) (fun i => s.pos _) hc (fun i => (w.data _).fits) hf hl hbound
  choose len h₁ h₂ h₃ using fun i => pole_offset (j i) (u i)
  let pick (i : ℕ) : Record s d K C H η c D :=
    ⟨w.index (v (q i)),w.x (v (q i)),w.y (v (q i)),w.A (v (q i)),w.r (v (q i)),
      j i,u i,len i,hv' _,(w.data _).size,hc,hD,hsel i,h₁ i,h₂ i,h₃ i⟩
  have hm := hv.comp hq
  refine ⟨C,H,c,D,⟨⟨pick,w.t ∘ v ∘ q,fun _ => w.pos _,w.limit.comp hm,w.late.comp hm,?_,
    hj,?_,fun _ => (w.data _).marks⟩⟩⟩
  · exact tendsto_atTop_mono (fun i => (hsel i).first) (w.grows.comp hm)
  · exact fun i => (w.data _).lower.trans (Nat.cast_le.mpr (hsel i).first)

namespace Run

variable (w : Run s d K C H η c D)

def index (i : ℕ) := (w.pick i).i
def width (i : ℕ) := 4*(w.pick i).j
def read (i : ℕ) := (w.pick i).normalized
def aux (i : ℕ) := (w.pick i).adjusted
def site (i : ℕ) := (w.pick i).pole

theorem width_pos (i : ℕ) : 0 < w.width i := by
  have := (w.pick i).radius
  unfold width
  omega

theorem wide : Tendsto w.width atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) w.grows

theorem relative : Tendsto (fun i => (w.width i:ℝ)/s.n (w.index i)) atTop (𝓝 0) := by
  simpa only [width,index,Record.step,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_zero]
    using w.small.const_mul 4

theorem fits (k : ℕ) : ∀ᶠ i in atTop, k*(w.pick i).j ≤ (w.pick i).A := by
  have hh := w.small.const_mul (k:ℝ)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_le_const (w.pick 0).setup.positive] with i hi
  rw [Record.step,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr (s.pos _))] at hi
  exact_mod_cast hi.trans (w.pick i).setup.large

theorem mass (hs : s.Bounds) :
    Tendsto (fun i => (w.width i:ℝ) * Thermal.m (s.β (w.index i))) atTop (𝓝 0) := by
  have h := w.relative.mul (hs.mass.comp w.late)
  rw [zero_mul] at h
  refine h.congr fun i => ?_
  simp only [Function.comp_apply,index,← mul_assoc,div_mul_cancel₀ _
    (Nat.cast_pos.mpr (s.pos _) : (0:ℝ) < s.n (w.pick i).i).ne']

include w in
theorem tangent (b : Insertion.Base ν S hS p) :
    ∃ (e : Run s d K C H η c D) (Q : FieldLaw 2) (m : Horizon.Scale ν S hS p Q),
      (∀ i, m.u i = 64*e.width i) ∧ m.β = s.β ∘ e.index ∧ m.law = s.law ∘ e.index := by
  have hl : Tendsto (fun i => 64*w.width i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by decide : 0 < 64)) w.wide
  have ht : Tendsto (fun i => ((64*w.width i:ℕ):ℝ) / s.n (w.index i)) atTop (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,mul_zero] using w.relative.const_mul 64
  obtain ⟨j,Q,m,hj,hu,hn⟩ := s.subscale b (v := w.index)
    (fun i => Nat.mul_pos (by decide) (w.width_pos i)) hl ht
  have ht' := hj.tendsto_atTop
  let e : Run s d K C H η c D := ⟨w.pick ∘ j,w.t ∘ j,fun _ => w.pos _,w.limit.comp ht',
    w.late.comp ht',w.grows.comp ht',w.small.comp ht',fun _ => w.lower _,fun _ => w.marks _⟩
  refine ⟨e,Q,m,fun i => congrFun hu i,?_,?_⟩
  · funext i
    rw [Horizon.Scale.β,hn]
    rfl
  · funext i
    rw [Horizon.Scale.law,hn]
    rfl

end Run
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
