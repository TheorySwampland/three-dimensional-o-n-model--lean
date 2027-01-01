module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Growth.Output
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All constants that govern the local predictions are fixed before the aperture exponents. The sensor and scalar use the same separation price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}

open Equator.Quiet.Profile.Transport
open Source.Representation
open Source.Lattice (siteAt)
open Equator.Quiet.Profile.Insertion (expense)
open StatisticalMechanics
open Equator.Quiet.Profile.Insertion (Frame Rate Edge rate edge pricing)
open Source.Insertion (drift)
open Source.Representation.Wall (width δ μ)
variable {s : Schedule ν B} {n m k : ℕ} {J R V c : ℝ}


structure Model (ν : Construction.Mesh.Grid.Law) (B L : ℝ) where
  base : Schedule ν B
  charge : base.C = L
  small : base.σ ≤ 1/2
  J : ℝ
  n : ℕ
  packing : Shield.Packing J n
  k : ℕ
  separate : Shield.Separation base.N k
  C : ℝ
  m : ℕ
  sensor : Gradient.Value ν B C m
  K : ℝ
  positive : 0 < K
  j : ℕ
  ratio : ∀ {F : Frame}, F.ν = ν → 0 ≤ F.t → 0 < F.ρ →
    j ≤ ⌈exp F.t⌉₊ → Pressure.Ratio F B K

theorem model (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ B) (L : ℝ) :
    Nonempty (Model ν B L) := by
  obtain ⟨P⟩ := pricing hν hb
  obtain ⟨T⟩ := rate hν
  obtain ⟨N,k,hk⟩ := Shield.separation ν
  obtain ⟨J,n,hn⟩ := Shield.packing ν
  obtain ⟨C,m,hm⟩ := Gradient.value hν hb
  obtain ⟨K,hK,j,hj⟩ := Pressure.ratio hν hb
  obtain ⟨W,hW,hw⟩ := edge
  exact ⟨⟨⟨P,T,L,W,0,0,1,N,min (1/2) T.E.α,hb,hw,hW,le_rfl,hk.pos.le,
    ⟨lt_min (by norm_num) T.E.test.gain,min_le_right ..⟩⟩,rfl,min_le_left ..,
    J,n,hn,k,hk,C,m,hm,K,hK,j,hj⟩⟩

structure Sizes (T : Rate ν) (u l : ℝ) : Prop where
  small : u ≤ reach T
  thin : 4*l ≤ μ T*(u/2)
  cubic : l^2 ≤ (μ T*(u/2))^3
  positive : 0 < u

theorem sizes (T : Rate ν) (hb : 0 < b) (hc : 0 < c) (hd : 4*c ≤ b) :
    ∀ᶠ M : ℝ in atTop, Sizes T (exp (-c*M)) (exp (-b*M)) := by
  have hh := tendsto_id.const_mul_atTop hc
  have ht (z : ℝ) (hz : 0 < z) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
  have hp := (Wall.μ_mem T).1
  filter_upwards [(tendsto_exp_neg_atTop_nhds_zero.comp hh).eventually_le_const (reach_pos T),
    (ht (b-c) (by linarith only [hc,hd])).eventually_le_const
      (by positivity : 0 < μ T/8),
    (ht (2*b-3*c) (by linarith only [hb,hd])).eventually_le_const
      (by positivity : 0 < (μ T/2)^3)] with M h₁ h₂ h₃
  refine ⟨by rw [neg_mul]; exact h₁,?_,?_,exp_pos _⟩
  · change exp (-((b-c)*M)) ≤ μ T/8 at h₂
    have he := mul_le_mul_of_nonneg_right h₂ (exp_pos (-c*M)).le
    rw [← exp_add,show -((b-c)*M)+(-c*M) = -b*M by ring] at he
    linarith only [he]
  change exp (-((2*b-3*c)*M)) ≤ (μ T/2)^3 at h₃
  have he := mul_le_mul_of_nonneg_right h₃ (pow_pos (exp_pos (-c*M)) 3).le
  rw [← exp_natCast_mul,← exp_add,show -((2*b-3*c)*M)+(3:ℕ)*(-c*M) =
    (2:ℕ)*(-b*M) by push_cast; ring,exp_natCast_mul,exp_natCast_mul] at he
  exact he.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
