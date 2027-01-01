module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Motion
import Mathlib.Tactic.Positivity

/-! After shrinking the neighbourhood we can use both estimates
at the same observation. The resulting identity has exactly the
chosen mixed response, including its unnormalized amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter Real Set Stress.Fixed
open Peak Peak.Curvature
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable (s : Scene hν hS hp) (r : Rates)

def ExchangeLaw (γ : ℝ) :=
  ∃ A : s.Chart, A.β = s.initial.A.β ∧ A.γ = γ ∧
    ∃ C N : ℝ, ∃ η > (0:ℝ), ∀ z, s.Valid z → N ≤ z.depth → z.ν ≤ η →
      s.ExchangeAt r A C z

def narrow_chart (V : Set (FieldLaw 2)) (ho : IsOpen V) (hv : s.F ⊆ V)
    (A : s.Chart) : (s.narrow V ho hv).Chart :=
  { A with
    estimate := fun L R hL hO =>
      A.estimate L R hL fun t ht => s.narrow_subset (ho := ho) (hv := hv) (hO t ht)
    pointwise := fun t L R P hP hL hO =>
      A.pointwise t L R P hP hL (hO.mono fun _ h x hx =>
        s.narrow_subset (ho := ho) (hv := hv) (h x hx)) }

variable {s r} {δ C₀ γ : ℝ}

set_option maxHeartbeats 800000 in
theorem combine (hd : δ ≤ 1) (hr : s.Room r δ C₀)
    {V : Set (FieldLaw 2)} (hV : IsOpen V) (hf : s.F ⊆ V)
    (hx : s.ExchangeLaw r γ) (hy : s.RawBound r γ) (w : Cutoff) :
    ∃ (U : Set (FieldLaw 2)) (ho : IsOpen U) (hF : s.F ⊆ U), U ⊆ V ∧
      let q := s.narrow U ho hF
      ∃ A : q.Chart, A.β = s.initial.A.β ∧
        ∃ (ε : ℝ) (he : 0 < ε) (M : Exchange.Motion A w q.signal q.shift he),
          M.identity.diff = s.diff r := by
  obtain ⟨A,hβ,hγ,B,m,η,hη,hstep⟩ := hx
  obtain ⟨W,hw,hW,D,hD,n,ζ,hζ,hraw⟩ := hy
  let U := W ∩ V
  have ho : IsOpen U := hw.inter hV
  have hF : s.F ⊆ U := subset_inter hW hf
  let q := s.narrow U ho hF
  let a := s.narrow_chart U ho hF A
  let C := max D (max B a.C)
  let N := max s.threshold (max m n)
  let ε := min η ζ
  have he : 0 < ε := lt_min hη hζ
  have hc : D ≤ C := le_max_left ..
  let E := a.correction w q.signal q.shift he
  have apply_valid {z : Sample} (hz : Sample.Valid E z) :
      s.Valid z ∧ ∀ t ∈ Icc z.L z.R, series ν S p t ∈ U :=
    s.narrow_valid (ho := ho) (hv := hF) (valid (s := q) hz)
  have hε {z : Sample} (hz : Sample.Valid E z) : z.ν ≤ η ∧ z.ν ≤ ζ :=
    le_min_iff.mp (show z.ν ≤ ε from hz.1.2)
  refine ⟨U,ho,hF,inter_subset_right,a,hβ,ε,he,⟨C,N,s.diff r,zero_le_one.trans (hD.trans hc),
    (le_max_right ..).trans (le_max_right ..),?_,?_,?_⟩,rfl⟩
  · intro z hz hn
    exact diff_measurable hd hr (apply_valid hz).1 ((le_max_left ..).trans hn)
  · intro z hz hn t ht
    obtain ⟨h₁,h₂⟩ := apply_valid hz
    have hb := hraw z h₁ (fun t ht => (h₂ t ht).1) ((le_max_right ..).trans ((le_max_right ..).trans hn))
      (hε hz).2 t ht
    change Peak.Curvature.Raw C (A.γ * scale A.β z.L z.R z.j) (Sample.size E z ^ 2)
      (exp (-(4 * (A.γ * scale A.β z.L z.R z.j)))) (s.diff r z.L z.R z.j t)
    rw [hγ,hβ,size_eq (s := q) (E := E) hβ]
    exact Exchange.raw_mono hb (sq_nonneg _) (exp_pos _).le hc
  intro z hz hn
  have ha := hstep z (apply_valid hz).1 ((le_max_left ..).trans ((le_max_right ..).trans hn))
    (hε hz).1
  change let x := A.γ * scale A.β z.L z.R z.j
         let y := A.γ * scale A.β z.L z.R (z.j+1 : ℕ)
         let next := A.profile z.L z.R (z.j+1)
         ∃ H V P Q, Exchange.Equation x C H V P Q (s.diff r z.L z.R z.j) ∧
           H 0 = A.profile z.L z.R z.j ∧ Controlled C x (H 1) ∧ ContinuousOn next (Exchange.band y) ∧
           ∀ a ∈ Exchange.band (x/2), |H 1 a - next a| ≤ C * exp (-x)
  rw [hβ]
  exact increase ha ((le_max_left ..).trans (le_max_right ..))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
