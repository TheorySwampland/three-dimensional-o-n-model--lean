module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse.Cluster
import NonzeroQFT.AngularVolume

/-! A separated kernel of degree n + m determines products of
separated entries of degrees n and m. First translate two fixed
families of compact windows apart and only then shrink both families.
No pointwise decay estimate at a moving point is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open FirstZero.Ball (RealWord Separate reading integrate eventually_separate word_limit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {n m : ℕ} {P Q : FieldLaw 2} {M N : MomentFamily 2}
    {W V : JointDistribution 2 (Fin 2)} {K L : Kernel 2}
    {f : Fin n → RealTest} {g : Fin m → RealTest}
    {x : Config 2 n} {y : Config 2 m}

def Agree (K L : Kernel 2) (n : ℕ) : Prop :=
  ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x → K n l x = L n l x

variable (hr : Reconstructs P M W) (hk : RepresentsSeparated M K)
    (ht : Reconstructs Q N V) (hl : RepresentsSeparated N L)

include hr hk ht hl

theorem read_eq (h : Agree K L n) (l : Fin n → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hd : Separate f) :
    RealWord P l f = RealWord Q l f := by
  rw [reading hr.1 hk l f hf hd, reading ht.1 hl l f hf hd, integrate, integrate]
  apply integral_congr_ae
  filter_upwards [ae_injective_config n] with z hz
  rw [h l z hz]

theorem pair_eq (h : Agree K L (n+m)) (l : Fin n → Fin 2) (b : Fin m → Fin 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hg : ∀ i, HasCompactSupport ⇑(g i))
    (hd : Separate f) (he : Separate g) :
    RealWord P l f * RealWord P b g = RealWord Q l f * RealWord Q b g :=
  tendsto_nhds_unique_of_eventuallyEq (cluster hr l b f g) (cluster ht l b f g)
    ((separate hf hg hd he).mono fun t h' =>
      read_eq hr hk ht hl h (Fin.append l b) (compact hf hg t) h')

theorem product_eq (h : Agree K L (n+m)) (l : Fin n → Fin 2) (b : Fin m → Fin 2)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    K n l x * K m b y = L n l x * L m b y := by
  have hf := Rotation.probes_bump x
  have hg := Rotation.probes_bump y
  have hr₀ := Rotation.radius_tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    ((word_limit hr.1 hk l hx hr₀ hf).mul (word_limit hr.1 hk b hy hr₀ hg))
    ((word_limit ht.1 hl l hx hr₀ hf).mul (word_limit ht.1 hl b hy hr₀ hg)) ?_
  filter_upwards [eventually_separate hx hr₀ hf, eventually_separate hy hr₀ hg] with j hj hj'
  exact pair_eq hr hk ht hl h l b (fun i => (hf j i).hasCompactSupport)
    (fun i => (hg j i).hasCompactSupport) hj hj'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Sparse
end
