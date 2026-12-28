module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Product
import NonzeroQFT.AngularVolume

/-! Elimination of a global factor in an even separated moment.
A single calibrated pair with nonzero reading is enough to identify
the factor. Its value need not be bounded or positive in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Ball (RealWord Separate reading integrate eventually_separate word_limit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open Equator.Rigid.Sparse (Agree cluster separate compact)
open scoped Topology

variable {n m : ℕ} {P Q : FieldLaw 2} {M N : MomentFamily 2}
    {W V : JointDistribution 2 (Fin 2)} {K L : Kernel 2} {d : ℝ}
    {f : Fin n → RealTest} {g : Fin m → RealTest}
    {x : Config 2 n} {y : Config 2 m}

def Multiple (K L : Kernel 2) (n : ℕ) (d : ℝ) : Prop :=
  ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x → K n l x = d * L n l x

namespace Multiple

variable (hr : Reconstructs P M W) (hk : RepresentsSeparated M K)
    (ht : Reconstructs Q N V) (hl : RepresentsSeparated N L)

include hr hk ht hl

theorem read (h : Multiple K L n d) (l : Fin n → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    RealWord P l f = d * RealWord Q l f := by
  rw [reading hr.1 hk l f hf hd,reading ht.1 hl l f hf hd,integrate,integrate,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_injective_config n] with z hz
  rw [h l z hz]
  ring

theorem pair (h : Multiple K L (n+m) d) (l : Fin n → Fin 2) (b : Fin m → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i))
    (hd : Separate f) (he : Separate g) :
    RealWord P l f * RealWord P b g = d * (RealWord Q l f * RealWord Q b g) :=
  tendsto_nhds_unique_of_eventuallyEq (cluster hr l b f g) ((cluster ht l b f g).const_mul d)
    ((separate hf hg hd he).mono fun t h' =>
      h.read hr hk ht hl (Fin.append l b) (compact hf hg t) h')

theorem product (h : Multiple K L (n+m) d) (l : Fin n → Fin 2) (b : Fin m → Fin 2)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    K n l x * K m b y = d * (L n l x * L m b y) := by
  have hf := Rotation.probes_bump x
  have hg := Rotation.probes_bump y
  have hr₀ := Rotation.radius_tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    ((word_limit hr.1 hk l hx hr₀ hf).mul (word_limit hr.1 hk b hy hr₀ hg))
    (((word_limit ht.1 hl l hx hr₀ hf).mul (word_limit ht.1 hl b hy hr₀ hg)).const_mul d) ?_
  filter_upwards [eventually_separate hx hr₀ hf,eventually_separate hy hr₀ hg] with j hj hj'
  exact h.pair hr hk ht hl l b (fun i => (hf j i).hasCompactSupport)
    (fun i => (hg j i).hasCompactSupport) hj hj'

variable {v : Config 2 2} {a : Fin 2 → Fin 2} (hi : Function.Injective v)
    (he : K 2 a v = L 2 a v) (hu : L 2 a v ≠ 0)

include hi he hu

theorem down (h : Multiple K L (n+2) d) : Multiple K L n d := by
  intro l x hx
  have ht' := h.product hr hk ht hl l a hx hi
  rw [he,← mul_assoc] at ht'
  exact mul_right_cancel₀ hu ht'

theorem descend (h : Multiple K L (m+m) d) (hn : n ≤ m) : Multiple K L (n+n) d := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [show m.succ+m.succ = m+m+2 by omega] at h
    exact ih (h.down hr hk ht hl hi he hu)

theorem one (h : Multiple K L (m+m) d) (hm : 1 ≤ m) : d = 1 := by
  have hd := h.descend hr hk ht hl hi he hu hm a v hi
  exact mul_right_cancel₀ hu (hd.symm.trans (he.trans (one_mul _).symm))

theorem agree (h : Multiple K L (m+m) d) (hm : 1 ≤ m) : Agree K L (m+m) := by
  intro l x hx
  rw [h l x hx,h.one hr hk ht hl hi he hu hm,one_mul]

end Multiple

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse
end
