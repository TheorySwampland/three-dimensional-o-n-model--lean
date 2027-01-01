module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-hole estimates hold with one fixed cost on the translated charts. The allowance precedes all physical rates, including the final angular rate. -/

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

open Peak (Sample)
open Peak.Curvature
variable {o : Scene hν hS hp} {w : Window}


theorem target (o : Scene hν hS hp) (h : Geometric o) (h' : GeometricOuter o) :
    Target o := by
  obtain ⟨δ,hδ,C,hC,B,hB,K,hK,h⟩ := h
  obtain ⟨δ',hδ',C',_,B',hB',K',hK',h'⟩ := h'
  obtain ⟨Z,R,_,A,hA,h₁⟩ := panels o hB hK
  obtain ⟨Z',R',_,A',hA',h₂⟩ := panels o hB' hK'
  let d := min (1/8) (min δ δ')
  have hd : d ≤ δ := (min_le_right ..).trans (min_le_left ..)
  have hd' : d ≤ δ' := (min_le_right ..).trans (min_le_right ..)
  have hp : 0 < d := lt_min (by norm_num) (lt_min hδ.1 hδ'.1)
  refine ⟨d,⟨hp,hd.trans hδ.2⟩,max C C',hC.trans (le_max_left ..),
    max A A',hA.trans (le_max_left ..),?_⟩
  intro r hr γ hγ
  have hg := hγ.1
  have h₀ := Scene.relax hr (show d ≤ 1/8 from min_le_left ..)
    (hC.trans (le_max_left ..))
  obtain ⟨η,hη,N,hx⟩ := h₁ r h₀ γ hg
  obtain ⟨η',hη',N',hx'⟩ := h₂ r h₀ γ hg
  obtain ⟨L,ε,hε,hy⟩ := h r (Scene.relax hr hd (le_max_left ..)) γ
    ⟨hg,hγ.2.trans (mul_le_mul_of_nonneg_right hd hr.field.1.le)⟩
  obtain ⟨L',ε',hε',hy'⟩ := h' r (Scene.relax hr hd' (le_max_right ..)) γ
    ⟨hg,hγ.2.trans (mul_le_mul_of_nonneg_right hd' hr.field.1.le)⟩
  refine ⟨max (max N L) (max N' L'),min (min η ε) (min η' ε'),
    lt_min (lt_min hη hε) (lt_min hη' hε'),?_,?_⟩
  · intro z hz hn he M F w t ht σ hσ
    simp only [max_le_iff] at hn
    simp only [le_min_iff] at he
    exact active_inner (hx z hz hn.1.1 he.1.1) (zero_le_one.trans hA) (le_max_left ..)
      hg t ht (hy z hz hn.1.2 he.1.2 σ hσ)
  intro z hz hn he M F w t ht σ hσ c hc c' hc'
  simp only [max_le_iff] at hn
  simp only [le_min_iff] at he
  exact active_outer (hx' z hz hn.2.1 he.2.1) (zero_le_one.trans hA') (le_max_right ..)
    hg ((exp_pos _).trans_le hσ.1) t c c' (hy' z hz hn.2.2 he.2.2 t ht σ hσ c hc c' hc')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
