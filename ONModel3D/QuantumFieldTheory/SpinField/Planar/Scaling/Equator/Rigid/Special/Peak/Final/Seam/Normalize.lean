module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Raw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare normalized signed readings by using a one-sided estimate on the masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Price (Paid Packing bundle Hole)
open Single
open Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Equator.Quiet.Profile.Insertion (CompactSource)
variable {ν : Construction.Mesh.Grid.Law} {i : ℕ} {Z W D U : Finset Site}
    {p₀ p₁ h₀ : Site → ℝ} {C B r : ℝ}

variable {ι : Type} {b₀ : ι → Hole} {I : Finset ι} {η : ℝ}

theorem normalized {u v j k E L : ℝ} (hj : 0 < j) (hk : 0 < k)
    (hl : 0 ≤ L) (h : |v-u| ≤ L*E*j)
    (hm : |k-j| ≤ E*j) (hv : |v| ≤ L*k) :
    |u/j-v/k| ≤ L*(2*E) := by
  have hi : u/j-v/k = (u-v)/j + (v/k)*((k-j)/j) := by field_simp; ring
  have hh : |(u-v)/j| ≤ L*E := by rwa [abs_div,abs_of_pos hj,abs_sub_comm,div_le_iff₀ hj]
  have hp : |(k-j)/j| ≤ E := by rwa [abs_div,abs_of_pos hj,div_le_iff₀ hj]
  have ht : |v/k| ≤ L := by rwa [abs_div,abs_of_pos hk,div_le_iff₀ hk]
  rw [hi]
  refine (abs_add_le ..).trans ((add_le_add hh ?_).trans_eq (by ring : L*E+L*E = _))
  rw [abs_mul]
  exact mul_le_mul ht hp (abs_nonneg _) hl

structure Pair (F G : Frame) (f g : Point 2 → ℝ) (i : ℕ) (B C H K r : ℝ) : Prop where
  law : IsFreeBoundaryState betaChi F.ν
  equal : G.ν = F.ν
  left : 0 < F.ρ
  right : 0 < G.ρ
  first : PositiveSource f H
  second : PositiveSource g H
  close : Close F.ν i B r (F.site f) (G.site g)
  rate : Price.Rate K
  price : Pressure.Finite F.ν i (B+4) 4 C
  nonneg : 0 ≤ C

theorem Pair.result {f' g' : Point 2 → ℝ} (h : Pair F G f g i B C H K r)
    (hf : PositiveSource f' H) (hg : PositiveSource g' H) (hf' : f' ≤ f) (hg' : g' ≤ g)
    (hc : Close F.ν i B r (F.site f') (G.site g'))
    (hd : Packing D U b₀ I) (hu : F.CoversField f' U) (hv : G.CoversField g' U) :
    |Source.Expansion.raw F f' (bundle b₀ I 1)/F.mass f - Source.Expansion.raw G g' (bundle b₀ I 1)/G.mass g| ≤
      charge K b₀ I * (2*(r*(4*C))) := by
  have hν : IsFreeBoundaryState betaChi G.ν := by rw [h.equal]; exact h.law
  have hl : 0 ≤ charge K b₀ I := h.rate.price_nonneg ..
  have hp := h.nonneg
  have hr := h.close.radius.1
  have h₁ := Frame.mass_mono h.law h.left hf.toCompactSource h.first.toCompactSource hf.nonneg hf'
  have h₂ := Frame.mass_mono hν h.right hg.toCompactSource h.second.toCompactSource hg.nonneg hg'
  exact normalized
    (zero_lt_one.trans_le (Frame.mass_one h.law h.left h.first.toCompactSource h.first.nonneg))
    (zero_lt_one.trans_le (Frame.mass_one hν h.right h.second.toCompactSource h.second.nonneg))
    hl
    ((raw_close h.law h.equal h.left h.right hf hg h.rate hd hu hv hc h.price).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (mass_close h.law h.equal h.left h.right h.first h.second h.rate h.close h.price)
    ((packed hν h.right hg h.rate hd hv).trans (mul_le_mul_of_nonneg_left h₂ hl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
